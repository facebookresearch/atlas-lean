/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.LTL.OmegaWord
public import Mathlib.ModelTheory.Bundled

/-!
# Temporal stream logic modulo theories

Temporal stream logic uses the LTL connectives over update and predicate atoms. A computation
simultaneously assigns a first-order term to every cell at each step. An update atom inspects
that assignment syntactically, whereas a predicate atom evaluates terms using the cell values
at that position. The source fixes a finite type of cells; the definitions are parameterized by
the cell type, with the source's semantics obtained by taking it finite.

See Finkbeiner, Heim and Passing, *Temporal stream logic modulo theories*,
[§§3.1–3.2](https://arxiv.org/abs/2104.14988v2).
-/

@[expose] public section

namespace Cslib.Logic.TSL

open _root_.FirstOrder.Language.Structure (RelMap)

universe u v c w

variable {L : _root_.FirstOrder.Language.{u, v}} {Cell : Type c}

/-- A cell-update atom names its target cell and right-hand term. A predicate atom applies a
relation symbol to a tuple of terms of the indicated arity. -/
inductive Atom (L : _root_.FirstOrder.Language.{u, v}) (Cell : Type c) where
  /-- A syntactic update of `cell` by `term`. -/
  | update (cell : Cell) (term : L.Term Cell)
  /-- An interpreted test of the values of the argument terms. -/
  | check {n : ℕ} (rel : L.Relations n) (args : Fin n → L.Term Cell)

/-- Temporal stream formulas have the ordinary LTL syntax with update and predicate atoms. -/
abbrev Formula (L : _root_.FirstOrder.Language.{u, v}) (Cell : Type c) := LTL.Formula (Atom L Cell)

/-- At each step a computation assigns to every cell a term over the cells. -/
abbrev Computation (L : _root_.FirstOrder.Language.{u, v}) (Cell : Type c) :=
  ωSequence (Cell → L.Term Cell)

namespace Computation

/-- The symbolic term of a cell at step `i`, in the initial cells. Every right-hand side at a
step is substituted using the same preceding assignment. -/
def unfoldCells (σ : Computation L Cell) : ℕ → Cell → L.Term Cell
  | 0 => .var
  | i + 1 => fun x => (σ i x).subst (unfoldCells σ i)

/-- Symbolic evaluation inserts the unfolded cell terms into `t`. -/
def unfoldTerm (σ : Computation L Cell) (i : ℕ) (t : L.Term Cell) : L.Term Cell :=
  t.subst (σ.unfoldCells i)

/-- Unfolding a lone cell variable returns its symbolic term at the given step. -/
@[simp]
theorem unfoldTerm_var (σ : Computation L Cell) (i : ℕ) (x : Cell) :
    σ.unfoldTerm i (.var x) = σ.unfoldCells i x := rfl

variable {M : Type w} [L.Structure M]

/-- Realize the unfolded cell term in the structure using the designated initial values. -/
def cellValue (σ : Computation L Cell) (initial : Cell → M) (i : ℕ) (x : Cell) : M :=
  (σ.unfoldCells i x).realize initial

/-- At time zero every cell has its initial value. -/
@[simp]
theorem cellValue_zero (σ : Computation L Cell) (initial : Cell → M) (x : Cell) :
    σ.cellValue initial 0 x = initial x := rfl

/-- The next cell value is evaluation of this step's right-hand side in the old valuation. -/
theorem cellValue_succ (σ : Computation L Cell) (initial : Cell → M) (i : ℕ) (x : Cell) :
    σ.cellValue initial (i + 1) x = (σ i x).realize (σ.cellValue initial i) :=
  _root_.FirstOrder.Language.Term.realize_subst

/-- Unfolding and then interpreting a term is the same as interpreting it in the current
cell valuation. -/
theorem realize_unfoldTerm (σ : Computation L Cell) (initial : Cell → M) (i : ℕ)
    (t : L.Term Cell) : (σ.unfoldTerm i t).realize initial =
      t.realize (σ.cellValue initial i) := _root_.FirstOrder.Language.Term.realize_subst

/-- The atom valuation at a time. Updates compare syntax; predicate atoms interpret the
results of substituting all current cell terms. -/
def holds (σ : Computation L Cell) (initial : Cell → M) (i : ℕ) : Atom L Cell → Prop
  | .update x t => σ i x = t
  | .check r ts => RelMap r (fun j => (σ.unfoldTerm i (ts j)).realize initial)

/-- Satisfaction at step `i` uses LTL on the time word with the computation's atom valuation. -/
def SatisfiesAt (σ : Computation L Cell) (initial : Cell → M) (i : ℕ)
    (φ : Formula L Cell) : Prop := LTL.Word.SatisfiesAt (σ.holds initial) ⟨id⟩ i φ

/-- An update atom is independent of the interpretation of its right-hand term. -/
@[simp]
theorem satisfiesAt_update (σ : Computation L Cell) (initial : Cell → M) (i : ℕ)
    (x : Cell) (t : L.Term Cell) :
    σ.SatisfiesAt initial i (.atom (.update x t)) ↔ σ i x = t := by
  simp only [SatisfiesAt, LTL.Word.SatisfiesAt, LTL.Word.Satisfies, ωSequence.drop]
  change σ.holds initial (0 + i) (.update x t) ↔ _
  rw [Nat.zero_add]
  rfl

/-- A predicate atom at step `i` uses arguments evaluated in that step's cell valuation. -/
@[simp]
theorem satisfiesAt_check (σ : Computation L Cell) (initial : Cell → M) (i : ℕ)
    {n : ℕ} (r : L.Relations n) (ts : Fin n → L.Term Cell) :
    σ.SatisfiesAt initial i (.atom (.check r ts)) ↔
      RelMap r (fun j => (ts j).realize (σ.cellValue initial i)) := by
  simp only [SatisfiesAt, LTL.Word.SatisfiesAt, LTL.Word.Satisfies, ωSequence.drop]
  change σ.holds initial (0 + i) (.check r ts) ↔ _
  simp only [Nat.zero_add, holds, realize_unfoldTerm]

/-- Negation holds exactly when its argument fails at the same time. -/
@[simp]
theorem satisfiesAt_not (σ : Computation L Cell) (initial : Cell → M) (i : ℕ)
    (φ : Formula L Cell) : σ.SatisfiesAt initial i (.not φ) ↔ ¬σ.SatisfiesAt initial i φ := Iff.rfl

end Computation

/-- Whether a formula contains the syntactic update assigning `t` to `x`. -/
def Formula.HasUpdate (x : Cell) (t : L.Term Cell) : Formula L Cell → Prop
  | .atom (.update y s) => y = x ∧ s = t
  | .atom (.check ..) | .top => False
  | .not φ | .next φ => Formula.HasUpdate x t φ
  | .and φ ψ | .until φ ψ => Formula.HasUpdate x t φ ∨ Formula.HasUpdate x t ψ

/-- A finitary computation uses only self-updates and update atoms of the given formula. -/
def Computation.Finitary (σ : Computation L Cell) (φ : Formula L Cell) : Prop :=
  ∀ i x, σ i x = .var x ∨ Formula.HasUpdate x (σ i x) φ

/-- Negating a formula does not change the updates that it permits in a finitary computation. -/
@[simp]
theorem Computation.finitary_not (σ : Computation L Cell) (φ : Formula L Cell) :
    σ.Finitary (.not φ) ↔ σ.Finitary φ := Iff.rfl

namespace Formula

/-- Satisfiability in `T`: some computation and initial valuation in a model of `T` satisfy the
formula at time zero. The model ranges over the indicated value universe. -/
def SatisfiableIn (T : L.Theory) (φ : Formula L Cell) : Prop :=
  ∃ (M : _root_.FirstOrder.Language.Theory.ModelType.{u, v, w} T)
    (σ : Computation L Cell) (initial : Cell → M),
    σ.SatisfiesAt initial 0 φ

/-- Validity in `T`: at time zero the formula holds for every execution over a model of `T` in
this value universe. -/
def ValidIn (T : L.Theory) (φ : Formula L Cell) : Prop :=
  ∀ (M : _root_.FirstOrder.Language.Theory.ModelType.{u, v, w} T)
    (σ : Computation L Cell) (initial : Cell → M),
    σ.SatisfiesAt initial 0 φ

/-- Finitary satisfiability in `T` restricts witnesses to computations finitary for the formula. -/
def FinitarySatisfiableIn (T : L.Theory) (φ : Formula L Cell) : Prop :=
  ∃ (M : _root_.FirstOrder.Language.Theory.ModelType.{u, v, w} T)
    (σ : Computation L Cell) (initial : Cell → M),
    σ.Finitary φ ∧ σ.SatisfiesAt initial 0 φ

/-- Finitary validity in `T` quantifies only over computations finitary for the formula. -/
def FinitaryValidIn (T : L.Theory) (φ : Formula L Cell) : Prop :=
  ∀ (M : _root_.FirstOrder.Language.Theory.ModelType.{u, v, w} T)
    (σ : Computation L Cell) (initial : Cell → M),
    σ.Finitary φ → σ.SatisfiesAt initial 0 φ

/-- A formula is satisfiable in a theory exactly when its negation is not valid in that theory. -/
theorem satisfiableIn_iff_not_validIn_not (T : L.Theory) (φ : Formula L Cell) :
    SatisfiableIn.{u,v,c,w} T φ ↔ ¬ValidIn.{u,v,c,w} T (.not φ) := by
  classical
  simp only [SatisfiableIn, ValidIn, Computation.satisfiesAt_not, not_forall, not_not]

/-- The same duality holds for finitary executions: negation preserves the available updates. -/
theorem finitarySatisfiableIn_iff_not_finitaryValidIn_not (T : L.Theory) (φ : Formula L Cell) :
    FinitarySatisfiableIn.{u,v,c,w} T φ ↔ ¬FinitaryValidIn.{u,v,c,w} T (.not φ) := by
  classical
  simp only [FinitarySatisfiableIn, FinitaryValidIn, Computation.finitary_not,
    Computation.satisfiesAt_not, not_forall, not_not, exists_prop]

end Formula

end Cslib.Logic.TSL
