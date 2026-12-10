/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Logics.LTL.Syntax
public import Mathlib.ModelTheory.Bundled

@[expose] public section

namespace Cslib.Logic.TemporalStreamLogicWanted

open _root_.FirstOrder (Language)
open _root_.FirstOrder.Language (Theory)

universe u v c w

/-- A syntactic cell update or an application of a predicate symbol to function terms. -/
inductive Atom (L : Language.{u, v}) (Cell : Type c) where
  | update (cell : Cell) (term : L.Term Cell)
  | check {n : ℕ} (predicate : L.Relations n) (args : Fin n → L.Term Cell)

/-- TSL uses LTL connectives over predicate and update atoms. -/
abbrev Formula (L : Language.{u, v}) (Cell : Type c) := Cslib.LTL.Formula (Atom L Cell)

/-- At every natural-number time, assign one function term to each cell. -/
abbrev Computation (L : Language.{u, v}) (Cell : Type c) := ℕ → Cell → L.Term Cell

/-- Symbolic cell values over the initial cells; all updates at a step use the same valuation. -/
def unfoldCells {L : Language.{u, v}} {Cell : Type c}
    (σ : Computation L Cell) : ℕ → Cell → L.Term Cell
  | 0 => .var
  | t + 1 => fun cell => (σ t cell).subst (unfoldCells σ t)

/-- Symbolic evaluation of a function term at a given time. -/
def unfoldTerm {L : Language.{u, v}} {Cell : Type c}
    (σ : Computation L Cell) (t : ℕ) (term : L.Term Cell) : L.Term Cell :=
  term.subst (unfoldCells σ t)

/-- Updates compare syntax; predicate arguments are symbolically unfolded and then interpreted. -/
def holds {L : Language.{u, v}} {Cell : Type c} {M : Type w} [L.Structure M]
    (σ : Computation L Cell) (initial : Cell → M) (t : ℕ) : Atom L Cell → Prop
  | .update cell term => σ t cell = term
  | .check predicate args =>
      _root_.FirstOrder.Language.Structure.RelMap predicate
        (fun j => (unfoldTerm σ t (args j)).realize initial)

/-- Satisfaction at a time, with next and strong until over the infinite computation. -/
def SatisfiesAt {L : Language.{u, v}} {Cell : Type c} {M : Type w} [L.Structure M]
    (σ : Computation L Cell) (initial : Cell → M) : ℕ → Formula L Cell → Prop
  | t, .atom atom => holds σ initial t atom
  | _, .top => True
  | t, .not φ => ¬ SatisfiesAt σ initial t φ
  | t, .and φ ψ => SatisfiesAt σ initial t φ ∧ SatisfiesAt σ initial t ψ
  | t, .next φ => SatisfiesAt σ initial (t + 1) φ
  | t, .until φ ψ =>
      ∃ k, SatisfiesAt σ initial (t + k) ψ ∧
        ∀ j < k, SatisfiesAt σ initial (t + j) φ

/-- Some computation and initial cell valuation in a nonempty model of the theory satisfy
the formula at time zero. Models range over the specified value universe. -/
def SatisfiableIn {L : Language.{u, v}} {Cell : Type c}
    (T : L.Theory) (φ : Formula L Cell) : Prop :=
  ∃ (M : Theory.ModelType.{u, v, w} T) (σ : Computation L Cell) (initial : Cell → M),
    SatisfiesAt σ initial 0 φ

/-- Every computation and initial cell valuation in every nonempty model of the theory satisfy
the formula at time zero, in the same value universe as satisfiability. -/
def ValidIn {L : Language.{u, v}} {Cell : Type c}
    (T : L.Theory) (φ : Formula L Cell) : Prop :=
  ∀ (M : Theory.ModelType.{u, v, w} T) (σ : Computation L Cell) (initial : Cell → M),
    SatisfiesAt σ initial 0 φ

/-- Temporal stream logic modulo theories: for finitely many cells, a TSL formula is
satisfiable in a first-order theory exactly when its negation is not valid in that theory.
Function symbols (including arity-zero constants), predicate symbols, terms, substitution,
and nonempty models use Mathlib's first-order language. The execution is a computation,
a model, and an initial cell valuation. Eventually and always are the existing LTL derived
connectives. Both sides quantify over models in the same arbitrary value universe.
The theory parameter includes the empty theory of uninterpreted functions, theories enforcing
an equality predicate to represent equality, and Presburger arithmetic with zero, one,
equality, and addition; no particular model of these theories is fixed.

Source: B. Finkbeiner, P. Heim and N. Passing, *Temporal stream logic modulo theories*,
FoSSaCS 2022, LNCS 13242, pp. 325–346, DOI: 10.1007/978-3-030-99253-8_17;
[arXiv:2104.14988v2](https://arxiv.org/abs/2104.14988v2), Section 3 (syntax, semantics,
satisfiability, validity and duality), Section 2 and Appendix A (first-order theories). -/
theorem_wanted satisfiableIn_iff_not_validIn_not
    {L : Language.{u, v}} {Cell : Type c} [Finite Cell]
    (T : L.Theory) (φ : Formula L Cell) :
    SatisfiableIn.{u, v, c, w} T φ ↔ ¬ ValidIn.{u, v, c, w} T (.not φ)

end Cslib.Logic.TemporalStreamLogicWanted
