/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.Modal.ALCSCCPlusPlus

/-!
# Tests for the semantics of ALCSCC++

The interpretation has two elements, one `r`-edge from `false` to `true`, and the concept name `A`
true only at `true`. In it:

* the global constraint `sat(|U| = 2)` holds everywhere;
* the local constraint `sat(|r| = 1)` holds exactly at `false`;
* `sat(A ⊆ r)`, which mixes a concept with a role, holds exactly at `false`;
* the nested `sat(|sat(|r| = 1)| = 1)` holds everywhere, since exactly one element has one
  successor.

The concept name `A` is satisfiable, and `A ⊓ ¬A` is not. The general semantics also takes the
infinite type `ℕ` of concept names, over which a concept name is satisfiable.
-/

open Cslib.Logic.Modal Cslib.Logic.Modal.ALC Cslib.Logic.Modal.ALCSCCPlusPlusWanted

namespace ALCSCCPlusPlusTest

-- Two elements, one edge from `false` to `true`, and `A` true only at `true`.
private abbrev model : FiniteInterpretation Unit Unit Empty where
  base :=
    { Domain := Bool
      nonempty_domain := ⟨false⟩
      modal := ⟨⟨fun _ x ys => x = false ∧ ys PUnit.unit = true⟩, fun x _ => x = true⟩
      individual := fun a => a.elim }
  finite_domain := inferInstanceAs (Finite Bool)

-- The set variables `r` and `A`.
private abbrev r : SetTerm (RoleTerm Unit false ⊕ ExtendedConcept Unit Unit false) :=
  .var (.inl (.forward ()))

private abbrev A : ExtendedConcept Unit Unit false := .alc (.atom ())

-- `sat(|r| = 1)`.
private abbrev oneSuccessor : ExtendedConcept Unit Unit false :=
  .sat (.atom (.intEq (.card r) (.constant 1)))

private theorem extension_A : (semantics Unit Unit false).extension model A = {true} := by
  rw [(semantics Unit Unit false).alc_extension]
  ext d
  simp [Satisfies]

-- The global constraint `sat(|U| = 2)` holds everywhere.
example : (semantics Unit Unit false).extension model
    (.sat (.atom (.intEq (.card .univ) (.constant 2)))) = Set.univ := by
  rw [(semantics Unit Unit false).sat_extension]
  ext d
  simp [Formula.Holds, Constraint.Holds, IntegerTerm.eval, SetTerm.eval]

-- The local constraint `sat(|r| = 1)` holds exactly at `false`.
private theorem extension_oneSuccessor :
    (semantics Unit Unit false).extension model oneSuccessor = {false} := by
  rw [(semantics Unit Unit false).sat_extension]
  ext d
  cases d <;> simp [Formula.Holds, Constraint.Holds, IntegerTerm.eval, SetTerm.eval,
    RoleTerm.successors, RoleTerm.Holds, Cslib.Frame.diagonal]

-- `sat(A ⊆ r)` holds exactly at `false`.
example : (semantics Unit Unit false).extension model
    (.sat (.atom (.subset (.var (.inr A)) r))) = {false} := by
  rw [(semantics Unit Unit false).sat_extension]
  ext d
  cases d <;> simp [Formula.Holds, Constraint.Holds, SetTerm.eval, extension_A,
    RoleTerm.successors, RoleTerm.Holds, Cslib.Frame.diagonal]

-- The nested `sat(|sat(|r| = 1)| = 1)` holds everywhere.
example : (semantics Unit Unit false).extension model
    (.sat (.atom (.intEq (.card (.var (.inr oneSuccessor))) (.constant 1)))) = Set.univ := by
  rw [(semantics Unit Unit false).sat_extension]
  ext d
  simp [Formula.Holds, Constraint.Holds, IntegerTerm.eval, SetTerm.eval, extension_oneSuccessor]

-- The concept name `A` is satisfiable.
example : (semantics Unit Unit false).Satisfiable A :=
  ⟨model, true, by rw [extension_A]; rfl⟩

-- One element at which every concept name holds, over the infinite type `ℕ` of concept names,
-- which the finite-signature `semantics` cannot take.
private def natModel : FiniteInterpretation ℕ Unit Empty where
  base :=
    { Domain := Unit
      nonempty_domain := ⟨()⟩
      modal := ⟨⟨fun _ _ _ => False⟩, fun _ _ => True⟩
      individual := fun a => a.elim }
  finite_domain := inferInstanceAs (Finite Unit)

-- Over `ℕ` concept names, the general semantics makes the concept name `0` satisfiable.
example : (semanticsOfSignature ℕ Unit false).Satisfiable (.alc (.atom 0)) :=
  ⟨natModel, (), by rw [(semanticsOfSignature ℕ Unit false).alc_extension]; exact trivial⟩

-- `A ⊓ ¬A` is not satisfiable.
example : ¬ (semantics Unit Unit false).Satisfiable (.and A (.not A)) := by
  rintro ⟨I, d, hd⟩
  rw [(semantics Unit Unit false).and_extension, (semantics Unit Unit false).not_extension] at hd
  exact hd.2 hd.1

end ALCSCCPlusPlusTest
