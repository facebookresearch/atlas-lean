/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.Register.InclusionReduction
public import CSLibExt.Computability.Automata.Register.UniversalDecision

/-!
# Deciding containment and equality of unambiguous register automata

Theorem 4 of Klin, Lasota, and Toruńczyk (FoSSaCS 2021): language containment and equality are
decidable for unambiguous register automata over the equality atoms `ℕ`. The paper obtains them
from decidability of universality through the reduction of containment and equality to
universality (`InclusionReduction.reduce`). Here that reduction is composed with the universality
procedure `UniversalDecision.FinRA.decideUniversal`, giving computable Boolean procedures on two
finite presentations.

## Main definitions

* `ListDesc.toFinRA`, `ListDesc.ofFinRA`: the two finite presentations over `ℕ` coincide.
* `InclusionReduction.universalityDecider`: `FinRA.decideUniversal` as a
  `UniversalityDecider`.
* `InclusionReduction.decideContainment`, `InclusionReduction.decideEquivalence`: containment and
  equality procedures on `ListDesc`s.
* `UniversalDecision.FinRA.decideContainment`, `UniversalDecision.FinRA.decideEquivalence`: the same
  procedures on `FinRA`s, with `Decidable` instances built from them.

## Main results

* `UniversalDecision.FinRA.decideContainment_iff` (**Theorem 4**, containment): for an unambiguous
  `B` and any `A`, `A.decideContainment B = true ↔ L(A) ⊆ L(B)`.
* `UniversalDecision.FinRA.decideEquivalence_iff` (**Theorem 4**, equality): for unambiguous `A`
  and `B`, `A.decideEquivalence B = true ↔ L(A) = L(B)`.

## References

* B. Klin, S. Lasota, and S. Toruńczyk, *Nondeterministic and co-Nondeterministic Implies
  Deterministic, for Data Languages*, FoSSaCS 2021, Section 7 (Theorem 4).
-/

@[expose] public section

namespace Cslib.Automata.Register

open UniversalDecision

namespace ListDesc

variable {S Q : Type*} {r : ℕ}

/-- A `ListDesc` over the equality atoms as a `FinRA`. -/
def toFinRA (D : ListDesc eqSig S Q r) : FinRA S Q r :=
  ⟨D.init, D.accept, D.rules⟩

/-- A `FinRA` as a `ListDesc` over the equality atoms. -/
def ofFinRA (A : FinRA S Q r) : ListDesc eqSig S Q r :=
  ⟨A.init, A.accept, A.rules⟩

@[simp]
theorem toRA_toFinRA (D : ListDesc eqSig S Q r) : D.toFinRA.toRA = D.toRA (eqStructure ℕ) := rfl

@[simp]
theorem toRA_ofFinRA (A : FinRA S Q r) : (ofFinRA A).toRA (eqStructure ℕ) = A.toRA := rfl

end ListDesc

namespace InclusionReduction

/-- The universality procedure `FinRA.decideUniversal`, as a `UniversalityDecider`. -/
def universalityDecider : UniversalityDecider where
  run := @fun _ _ _ _ _ _ _ D => D.toFinRA.decideUniversal
  run_iff := @fun _ _ _ _ _ _ _ D hD => D.toFinRA.decideUniversal_iff hD

variable {S QA QB : Type} [DecidableEq S] [Fintype QA] [DecidableEq QA] [Fintype QB]
  [DecidableEq QB] {rA rB : ℕ}

/-- Apply `FinRA.decideUniversal` to the reduction of `A` to `B` over the equality atoms `ℕ`. For
unambiguous `B`, this decides whether `L(A) ⊆ L(B)`. -/
def decideContainment (A : ListDesc eqSig S QA rA) (B : ListDesc eqSig S QB rB) : Bool :=
  containmentDecider universalityDecider A B

/-- Test containment in both directions over the equality atoms `ℕ`. For unambiguous `A` and `B`,
this decides language equality. -/
def decideEquivalence (A : ListDesc eqSig S QA rA) (B : ListDesc eqSig S QB rB) : Bool :=
  equivalenceDecider universalityDecider A B

omit [Fintype QA] in
theorem decideContainment_iff (A : ListDesc eqSig S QA rA) (B : ListDesc eqSig S QB rB)
    (hB : (B.toRA (eqStructure ℕ)).IsUnambiguous) :
    decideContainment A B = true ↔
      (A.toRA (eqStructure ℕ)).language ≤ (B.toRA (eqStructure ℕ)).language :=
  containmentDecider_correct _ A B hB

theorem decideEquivalence_iff (A : ListDesc eqSig S QA rA) (B : ListDesc eqSig S QB rB)
    (hA : (A.toRA (eqStructure ℕ)).IsUnambiguous) (hB : (B.toRA (eqStructure ℕ)).IsUnambiguous) :
    decideEquivalence A B = true ↔
      (A.toRA (eqStructure ℕ)).language = (B.toRA (eqStructure ℕ)).language :=
  equivalenceDecider_correct _ A B hA hB

end InclusionReduction

namespace UniversalDecision.FinRA

variable {S QA QB : Type} [DecidableEq S] [Fintype QA] [DecidableEq QA] [Fintype QB]
  [DecidableEq QB] {rA rB : ℕ}

/-- Convert the finite presentations to rule lists and test containment. For unambiguous `B`, the
test returns true exactly when `L(A) ⊆ L(B)`. -/
def decideContainment (A : FinRA S QA rA) (B : FinRA S QB rB) : Bool :=
  InclusionReduction.decideContainment (ListDesc.ofFinRA A) (ListDesc.ofFinRA B)

/-- Convert the finite presentations to rule lists and test containment in both directions. For
unambiguous `A` and `B`, the test returns true exactly when `L(A) = L(B)`. -/
def decideEquivalence (A : FinRA S QA rA) (B : FinRA S QB rB) : Bool :=
  InclusionReduction.decideEquivalence (ListDesc.ofFinRA A) (ListDesc.ofFinRA B)

omit [Fintype QA] in
/-- **Containment is decidable when the right-hand automaton is unambiguous.** For any `A` and
unambiguous `B`, `decideContainment` returns true exactly when `L(A) ⊆ L(B)`.

Source: Barloy and Clemente, *Bidimensional Linear Recursive Sequences and Universality of
Unambiguous Register Automata*, STACS 2021, Theorem 2 (containment, without guessing). -/
theorem decideContainment_iff (A : FinRA S QA rA) (B : FinRA S QB rB)
    (hB : B.toRA.IsUnambiguous) :
    A.decideContainment B = true ↔ A.toRA.language ≤ B.toRA.language :=
  InclusionReduction.decideContainment_iff (ListDesc.ofFinRA A) (ListDesc.ofFinRA B) hB

/-- **Language equality is decidable for two unambiguous register automata.** For unambiguous `A`
and `B`, `decideEquivalence` returns true exactly when `L(A) = L(B)`.

Source: Klin, Lasota and Toruńczyk, *Nondeterministic and co-Nondeterministic Implies
Deterministic, for Data Languages*, FoSSaCS 2021, §7, Theorem 4. -/
theorem decideEquivalence_iff (A : FinRA S QA rA) (B : FinRA S QB rB)
    (hA : A.toRA.IsUnambiguous) (hB : B.toRA.IsUnambiguous) :
    A.decideEquivalence B = true ↔ A.toRA.language = B.toRA.language :=
  InclusionReduction.decideEquivalence_iff (ListDesc.ofFinRA A) (ListDesc.ofFinRA B) hA hB

omit [Fintype QA] in
/-- Containment in an unambiguous register automaton is decidable. -/
def decidableLanguageLe (A : FinRA S QA rA) (B : FinRA S QB rB) (hB : B.toRA.IsUnambiguous) :
    Decidable (A.toRA.language ≤ B.toRA.language) :=
  decidable_of_iff _ (A.decideContainment_iff B hB)

/-- Equality of unambiguous register automata is decidable. -/
def decidableLanguageEq (A : FinRA S QA rA) (B : FinRA S QB rB) (hA : A.toRA.IsUnambiguous)
    (hB : B.toRA.IsUnambiguous) : Decidable (A.toRA.language = B.toRA.language) :=
  decidable_of_iff _ (A.decideEquivalence_iff B hA hB)

end UniversalDecision.FinRA

end Cslib.Automata.Register
