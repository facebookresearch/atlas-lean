/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Decidability.GroupSubsetMembership
import Mathlib.Algebra.Group.PUnit
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Data.Int.Basic

/-! # Tests for the fixed-subset membership problem -/

open Cslib.Decidability Cslib.Decidability.GroupSubsetMembership
open MathlibExt.GroupTheory.WordProblemSolvableShared (WordProblemSolvable)

private def evalInt : FreeGroup (Fin 1) →* Multiplicative ℤ :=
  FreeGroup.lift (fun _ ↦ Multiplicative.ofAdd 1)

private def positive : Set (Multiplicative ℤ) := {z | 0 < z.toAdd}

-- The fixed subset need not be a subgroup: it contains the generator, not the inverse or unit.
example : subsetMembership evalInt positive [(0, true)] ∧
    ¬ subsetMembership evalInt positive [(0, false)] ∧ ¬ subsetMembership evalInt positive [] := by
  simp [subsetMembership, evalInt, positive, FreeGroup.mk_eq_of, FreeGroup.mk_eq_inv_of,
    ← FreeGroup.one_eq_mk]

-- The same nonempty input word gives different answers for different fixed subsets.
example : subsetMembership evalInt ({Multiplicative.ofAdd 1} : Set (Multiplicative ℤ))
      [(0, true)] ∧ ¬ subsetMembership evalInt ({1} : Set (Multiplicative ℤ)) [(0, true)] := by
  simp [subsetMembership, evalInt, FreeGroup.mk_eq_of]

private theorem evalInt_surjective : Function.Surjective evalInt := by
  intro z
  refine ⟨FreeGroup.of 0 ^ z.toAdd, ?_⟩
  rw [map_zpow]
  simp only [evalInt, FreeGroup.lift_apply_of, ← ofAdd_zsmul, Int.zsmul_eq_mul, mul_one,
    ofAdd_toAdd]

-- A non-surjective evaluation can still reduce its word predicate to the problem over
-- actual generators. Here all its words represent the identity, outside the positive subset.
example : ManyOneReducible
    (subsetMembership (1 : FreeGroup (Fin 0) →* Multiplicative ℤ) positive)
    (subsetMembership evalInt positive) :=
  subsetMembership_manyOneReducible _ _ evalInt_surjective _

private def trivialEval (n : ℕ) : FreeGroup (Fin n) →* PUnit.{1} := 1

private theorem trivialEval_surjective (n : ℕ) : Function.Surjective (trivialEval n) :=
  fun y ↦ ⟨1, Subsingleton.elim _ y⟩

-- Transfer from one symbol to the empty alphabet and take the singleton specialization.
example : WordProblemSolvable (trivialEval 0) := by
  have h : SubsetMembershipSolvable (trivialEval 1) ({1} : Set PUnit.{1}) := by
    refine tm2Decidable_iff_computablePred.mpr
      (ComputablePred.computable_iff.mpr ⟨fun _ ↦ true, Computable.const true, ?_⟩)
    funext w
    exact propext ⟨fun _ ↦ rfl, fun _ ↦ (subsetMembership_singleton_one _ _).mpr
      (Subsingleton.elim _ _)⟩
  apply (subsetMembershipSolvable_singleton_one_iff _).mp
  exact (subsetMembershipSolvable_iff _ _ (trivialEval_surjective 0) (trivialEval_surjective 1)
    ({1} : Set PUnit.{1})).mpr h
