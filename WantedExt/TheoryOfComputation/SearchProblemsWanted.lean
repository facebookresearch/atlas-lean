/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Complexity.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import MathlibExt.Computability.Complexity

@[expose] public section

set_option autoImplicit false

namespace Cslib.SearchProblemsWanted

open Cslib.Complexity

/-- **Search relations.** A search relation is a binary relation on bitstrings, seen as a
function sending each pair of bitstrings to `true` exactly when the pair belongs to the
relation: `R x y = true` means `(x, y) ∈ R`. -/
abbrev SearchRel := List Bool → List Bool → Bool

/-- **Bitstring encoding of options.** `none` is encoded as the empty bitstring and `some a` as
`false` followed by the encoding of `a`; decoding inverts this. This fixes the encoding of
solver and reduction outputs, where `none` is the distinguished answer `no`. -/
instance {α : Type*} [MetaMathlibExt.BitstringEncoding α] :
    MetaMathlibExt.BitstringEncoding (Option α) where
  encode
    | none => []
    | some a => false :: MetaMathlibExt.BitstringEncoding.bitEncode a
  decode
    | [] => some none
    | false :: rest => (MetaMathlibExt.BitstringEncoding.bitDecode rest).map some
    | true :: _ => none
  decode_encode
    | none => rfl
    | some a => by simp

/-- **Search problems.** A search relation `R` on bitstrings (`R x y = true` means `(x, y) ∈ R`)
is a search problem when it is polynomially balanced — every solution `y` of `x` satisfies
`|y| ≤ p(|x|)` for a fixed polynomial `p` — and polynomial-time decidable, as a decision problem
on pairs, with respect to the canonical bitstring encodings.

Source: N. Megiddo and C. H. Papadimitriou, "On total functions, existence theorems and
computational complexity", Theoretical Computer Science 81:317–324, 1991. -/
def IsSearchProblem (R : SearchRel) : Prop :=
  (∃ p : Polynomial ℕ, ∀ x y : List Bool, R x y = true → y.length ≤ p.eval x.length) ∧
    IsPolyTime (fun q : List Bool × List Bool => R q.1 q.2)

/-- **The class FNP.** `FNP` is the class of search problems: polynomially balanced,
polynomial-time decidable relations on bitstrings.

Source: Megiddo–Papadimitriou 1991. -/
def FNP : Set SearchRel :=
  { R | IsSearchProblem R }

/-- **Search problems solvable in polynomial time.** A search relation `R` is solvable in
polynomial time when there is a polynomial-time solver that, given `x`, outputs `some y` with
`(x, y) ∈ R`, or `none` when `x` has no solution.

Source: Megiddo–Papadimitriou 1991. -/
def IsFPSolvable (R : SearchRel) : Prop :=
  ∃ solve : List Bool → Option (List Bool), IsPolyTime solve ∧ ∀ x : List Bool,
    match solve x with
    | some y => R x y = true
    | none => ∀ y : List Bool, R x y = false

/-- **The class FP.** `FP` is the subclass of `FNP` solvable in polynomial time.

Source: Megiddo–Papadimitriou 1991. -/
def FP : Set SearchRel :=
  { R | IsSearchProblem R ∧ IsFPSolvable R }

/-- **The class TFNP.** `TFNP` is the class of total search problems in `FNP`: search problems
in which every `x` has a solution.

Source: Megiddo–Papadimitriou 1991. -/
def TFNP : Set SearchRel :=
  { R | IsSearchProblem R ∧ ∀ x : List Bool, ∃ y : List Bool, R x y = true }

/-- **Search reductions.** A search reduction from `R` to `R'` is a pair of polynomial-time maps:
`A` sends instances of `R` to instances of `R'`, and `B` sends a pair `(x, y')` to a string or
to the distinguished answer `no` (`none`), such that for every `x`: (1) if `A x` has no
`R'`-solution then `x` has no `R`-solution; (2) for every `y'` with `(A x, y') ∈ R'`, if `x` has
an `R`-solution then `(x, B (x, y')) ∈ R`, and if `x` has none then `B (x, y') = no`. When `R'`
is total, condition (1) is vacuous and the `no` answers of `B` certify the unsolvable instances
of `R`.

Source: Megiddo–Papadimitriou 1991; Roughgarden, Stanford CS364A, Lecture 20, 2013. -/
def SearchRed (R R' : SearchRel) : Prop :=
  ∃ A : List Bool → List Bool, ∃ B : List Bool × List Bool → Option (List Bool),
    IsPolyTime A ∧ IsPolyTime B ∧ ∀ x : List Bool,
      ((∀ y' : List Bool, R' (A x) y' = false) → ∀ y : List Bool, R x y = false) ∧
        ∀ y' : List Bool, R' (A x) y' = true →
          (((∃ y : List Bool, R x y = true) →
            ∃ z : List Bool, B (x, y') = some z ∧ R x z = true) ∧
          ((∀ y : List Bool, R x y = false) → B (x, y') = none))

/-- **FNP-hardness.** A search relation is `FNP`-hard when every search problem has a search
reduction to it; the target need not itself belong to `FNP`. Hardness and completeness are taken
with respect to search reductions.

Source: Megiddo–Papadimitriou 1991. -/
def FNPHard (R : SearchRel) : Prop :=
  ∀ S : SearchRel, S ∈ FNP → SearchRed S R

/-- **FNP-completeness.** Membership in `FNP` together with `FNP`-hardness under search
reductions.

Source: Megiddo–Papadimitriou 1991. -/
def FNPComplete (R : SearchRel) : Prop :=
  R ∈ FNP ∧ FNPHard R

/-- **Search problems: FNP, FP, TFNP, search reductions, and the collapse equivalence.**
A search problem is a binary relation on bitstrings that is polynomially balanced and
decidable in polynomial time; `FNP` is the class of search problems and `FP` the subclass
solvable in polynomial time, and `FP = FNP` if and only if `P = NP`. `TFNP` is the class of
total search problems in `FNP`. A search reduction from `R` to `R'` is a pair of
polynomial-time maps `A` (instances of `R` to instances of `R'`) and `B` (sending a pair
`(x, y')` to a string or to the distinguished answer `no`) such that for every `x`: (1) if
`A x` has no `R'`-solution then `x` has no `R`-solution; (2) for every `y'` with
`(A x, y') ∈ R'`, if `x` has an `R`-solution then `(x, B (x, y')) ∈ R`, and if `x` has none
then `B (x, y') = no`. `FNP`-hardness and completeness are taken with respect to search
reductions. Each conjunct below restates one clause of the page as a characterization of the
corresponding definition; the collapse conjunct is the substantive theorem, and the remaining
conjuncts are discharged by unfolding the definitions.

Sources: N. Megiddo and C. H. Papadimitriou, "On total functions, existence theorems and
computational complexity", Theoretical Computer Science 81:317–324, 1991; T. Roughgarden,
Stanford CS364A Algorithmic Game Theory, Lecture 20, 2013. -/
public theorem_wanted search_problems_spec_wanted (R R' : SearchRel) :
    (R ∈ FNP ↔ IsSearchProblem R)
      ∧ (IsSearchProblem R ↔
        ((∃ p : Polynomial ℕ, ∀ x y : List Bool, R x y = true → y.length ≤ p.eval x.length) ∧
          IsPolyTime (fun q : List Bool × List Bool => R q.1 q.2)))
      ∧ (R ∈ FP ↔ (IsSearchProblem R ∧ IsFPSolvable R))
      ∧ (IsFPSolvable R ↔
        ∃ solve : List Bool → Option (List Bool), IsPolyTime solve ∧ ∀ x : List Bool,
          match solve x with
          | some y => R x y = true
          | none => ∀ y : List Bool, R x y = false)
      ∧ (FP = FNP ↔ P = NP)
      ∧ (R ∈ TFNP ↔ (IsSearchProblem R ∧ ∀ x : List Bool, ∃ y : List Bool, R x y = true))
      ∧ (SearchRed R R' ↔
        ∃ A : List Bool → List Bool, ∃ B : List Bool × List Bool → Option (List Bool),
          IsPolyTime A ∧ IsPolyTime B ∧ ∀ x : List Bool,
            (((∀ y' : List Bool, R' (A x) y' = false) → ∀ y : List Bool, R x y = false) ∧
              ∀ y' : List Bool, R' (A x) y' = true →
                (((∃ y : List Bool, R x y = true) →
                  ∃ z : List Bool, B (x, y') = some z ∧ R x z = true) ∧
                ((∀ y : List Bool, R x y = false) → B (x, y') = none))))
      ∧ (FNPHard R ↔ ∀ S : SearchRel, S ∈ FNP → SearchRed S R)
      ∧ (FNPComplete R ↔ (R ∈ FNP ∧ FNPHard R))

end Cslib.SearchProblemsWanted
