/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.Algebra.Field.Subfield.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.ModelTheory.Semantics
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

/-!
# Presburger arithmetic with scalar multiplications

A prenex sentence quantifies alternating blocks of integer variables over a Boolean combination
of affine inequalities. The coefficients lie in `ℤ[α]` for α-Presburger arithmetic, or in a
specified real subfield for the more general variant. Valuations are integer tuples, even when
coefficients are irrational. A translation into Mathlib's first-order syntax takes each affine
inequality as a relation symbol, with its standard interpretation on `ℤ`.

Source: Hieronymi, Nguyen, and Pak, *Presburger Arithmetic with algebraic scalar
multiplications*, [§§1.1 and 7](https://arxiv.org/abs/1805.03624v7), definitions (1.1) and (7.1).
-/

open scoped BigOperators

namespace FirstOrder.ScalarPresburger

universe u
variable {C : Type u} {n : ℕ}

/-- The ring `ℤ[α]` of integer polynomial expressions in a fixed real scalar. -/
abbrev AlphaCoefficients (α : ℝ) : Subalgebra ℤ ℝ := Algebra.adjoin ℤ {α}

/-- An affine expression in `n` variables, with its constant term kept separately. -/
structure Affine (C : Type u) (n : ℕ) where
  /-- Coefficient of each variable. -/
  coefficient : Fin n → C
  /-- Constant term. -/
  constant : C

/-- Evaluate the affine expression in the reals at an integer tuple. -/
def Affine.eval (f : Affine C n) (coe : C → ℝ) (x : Fin n → ℤ) : ℝ :=
  coe f.constant + ∑ i, coe (f.coefficient i) * (x i : ℝ)

/-- A Boolean combination of inequalities, each written as `f ≤ 0`. For coefficients in
`ℤ[α]` or a real subfield with the usual inclusion into `ℝ`, negate the coefficients and
constant to express `f < 0` as the negation of `-f ≤ 0`. -/
inductive Matrix (C : Type u) (n : ℕ) : Type u where
  /-- An affine inequality. -/
  | leZero : Affine C n → Matrix C n
  /-- Boolean negation. -/
  | neg : Matrix C n → Matrix C n
  /-- Boolean conjunction. -/
  | conj : Matrix C n → Matrix C n → Matrix C n

/-- Interpret the affine inequalities and Boolean connectives at an integer tuple. -/
def Matrix.Realize (coe : C → ℝ) (x : Fin n → ℤ) : Matrix C n → Prop
  | .leZero f => f.eval coe x ≤ 0
  | .neg p => ¬p.Realize coe x
  | .conj p q => p.Realize coe x ∧ q.Realize coe x

/-- Universal and existential are the two kinds of quantifier block. -/
inductive Quantifier where
  /-- All integer tuples in a block. -/
  | all
  /-- Some integer tuple in a block. -/
  | ex
  deriving DecidableEq

/-- A quantifier together with the number of integer variables it binds. -/
structure Block where
  /-- Universal or existential quantification. -/
  quantifier : Quantifier
  /-- Number of variables in the block. -/
  width : ℕ
  deriving DecidableEq

/-- A formula in prenex form with `n` remaining free slots. A block appends its variables
on the right of the tuple supplied to its body. -/
inductive Prenex (C : Type u) : ℕ → Type u where
  /-- The quantifier-free matrix. -/
  | matrix {n : ℕ} : Matrix C n → Prenex C n
  /-- A block of variables of one quantifier kind, followed by the rest of the formula. -/
  | block {n : ℕ} (b : Block) : Prenex C (n + b.width) → Prenex C n

/-- The blocks, in order from the outermost quantifier towards the matrix. -/
def Prenex.prefix : {n : ℕ} → Prenex C n → List Block
  | _, .matrix _ => []
  | _, .block b p => b :: p.prefix

/-- The formula holds for the given free tuple, quantifying each full block over `ℤ`. -/
def Prenex.Realize (coe : C → ℝ) : {n : ℕ} → Prenex C n → (Fin n → ℤ) → Prop
  | _, .matrix p, x => p.Realize coe x
  | _, .block b p, x =>
    match b.quantifier with
    | .all => ∀ y : Fin b.width → ℤ, p.Realize coe (Fin.append x y)
    | .ex => ∃ y : Fin b.width → ℤ, p.Realize coe (Fin.append x y)

/-- A closed prenex formula whose adjacent blocks alternate in quantifier kind. -/
structure Sentence (C : Type u) where
  /-- The closed formula. -/
  formula : Prenex C 0
  /-- Consecutive blocks do not have the same quantifier. -/
  alternating : formula.prefix.IsChain fun a b => a.quantifier ≠ b.quantifier

/-- Truth of a closed sentence for the specified interpretation of its coefficients. -/
def Sentence.TrueIn (s : Sentence C) (coe : C → ℝ) : Prop := s.formula.Realize coe Fin.elim0

/-- An α-Presburger sentence has coefficients in the ring `ℤ[α]`. -/
abbrev AlphaSentence (α : ℝ) := Sentence (AlphaCoefficients α)

/-- A `K`-Presburger sentence has coefficients in the real subfield `K`. -/
abbrev SubfieldSentence (K : Subfield ℝ) := Sentence K

/-- The α-Presburger theory consists of the sentences true under the real inclusion of `ℤ[α]`. -/
def alphaTheory (α : ℝ) : Set (AlphaSentence α) := {s | s.TrueIn Subtype.val}

/-- The `K`-Presburger theory consists of the sentences true under the real inclusion of `K`. -/
def subfieldTheory (K : Subfield ℝ) : Set (SubfieldSentence K) := {s | s.TrueIn Subtype.val}

/-- A relational language with one symbol for each affine inequality in each arity. -/
def language (C : Type u) : Language.{0, u} where
  Functions _ := Empty
  Relations := Affine C

/-- The standard integer structure interprets an affine relation as its real inequality. -/
@[instance_reducible]
def integerStructure (coe : C → ℝ) : (language C).Structure ℤ where
  funMap f := f.elim
  RelMap f x := f.eval coe x ≤ 0

/-- Translate a Boolean matrix to first-order syntax, keeping each variable in its original slot. -/
def Matrix.toFormula : Matrix C n → (language C).Formula (Fin n)
  | .leZero f => Language.Relations.formula (L := language C) f Language.Term.var
  | .neg p => p.toFormula.not
  | .conj p q => p.toFormula ⊓ q.toFormula

/-- The first-order translation of the matrix agrees with the affine semantics. -/
theorem Matrix.realize_toFormula (coe : C → ℝ) (x : Fin n → ℤ) (p : Matrix C n) :
    letI := integerStructure coe
    p.toFormula.Realize x ↔ p.Realize coe x := by
  let _ := integerStructure coe
  induction p with
  | leZero f => exact Iff.rfl
  | neg p ih => simpa only [toFormula, Realize, Language.Formula.realize_not] using not_congr ih
  | conj p q ihp ihq =>
    simpa only [toFormula, Realize, Language.Formula.realize_inf] using and_congr ihp ihq

/-- The two sets of slots in a block body are the outer variables and the new block variables. -/
def splitSlots (n k : ℕ) : Fin (n + k) → Fin n ⊕ Fin k :=
  Fin.addCases Sum.inl Sum.inr

private theorem append_eq_sumElim {k : ℕ} (x : Fin n → ℤ) (y : Fin k → ℤ) :
    Sum.elim x y ∘ splitSlots n k = Fin.append x y := by
  funext i
  refine Fin.addCases (fun l => ?_) (fun r => ?_) i
  · simp [splitSlots]
  · simp [splitSlots]

/-- Translate a prenex formula to first-order syntax, binding exactly the appended variables
at each block. -/
noncomputable def Prenex.toFormula : {n : ℕ} → Prenex C n → (language C).Formula (Fin n)
  | _, .matrix p => p.toFormula
  | n, .block b p =>
    let body := p.toFormula.relabel (splitSlots n b.width)
    match b.quantifier with
    | .all => body.iAlls (Fin b.width)
    | .ex => body.iExs (Fin b.width)

/-- First-order realization in the standard integer structure agrees with prenex truth. -/
theorem Prenex.realize_toFormula (coe : C → ℝ) (p : Prenex C n) (x : Fin n → ℤ) :
    letI := integerStructure coe
    p.toFormula.Realize x ↔ p.Realize coe x := by
  let _ := integerStructure coe
  induction p with
  | matrix p => exact p.realize_toFormula coe x
  | block b p ih =>
    cases b with
    | mk q k =>
      cases q with
      | all =>
        simp only [toFormula, Realize, Language.Formula.realize_iAlls,
          Language.Formula.realize_relabel, append_eq_sumElim]
        exact forall_congr' (fun y => ih (Fin.append x y))
      | ex =>
        simp only [toFormula, Realize, Language.Formula.realize_iExs,
          Language.Formula.realize_relabel, append_eq_sumElim]
        exact exists_congr (fun y => ih (Fin.append x y))

/-- The corresponding closed Mathlib sentence. -/
noncomputable def Sentence.toSentence (s : Sentence C) : (language C).Sentence :=
  s.formula.toFormula.relabel Fin.elim0

/-- The first-order sentence is true in the standard integer structure exactly when the
scalar Presburger sentence is true. -/
theorem Sentence.realize_toSentence (coe : C → ℝ) (s : Sentence C) :
    letI := integerStructure coe
    s.toSentence.Realize ℤ ↔ s.TrueIn coe := by
  let _ := integerStructure coe
  unfold Language.Sentence.Realize
  rw [toSentence, Language.Formula.realize_relabel]
  refine Iff.trans ?_ (s.formula.realize_toFormula coe Fin.elim0)
  exact iff_of_eq (congrArg (Language.Formula.Realize s.formula.toFormula)
    (funext fun i => i.elim0))

end FirstOrder.ScalarPresburger
