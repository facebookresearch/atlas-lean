/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.GroupGeneralizedPostCorrespondenceGpcpLinearTimeEquivalentRestricted

/-!
# Tests for GPCP normalization by fixed templates

Concrete evaluations by `rfl`: substitution into a template, application of identity
templates to a two-pair instance over two generators and to a restricted instance,
pair-count preservation, and the work bound. The theorem's forward templates restrict
the two-pair instance and preserve its pair count, and its reverse templates fix the
restricted test instance. In the free group on one generator, the empty word solves a
non-restricted instance and its normalized image is restricted and solvable, while a
non-restricted unsolvable instance stays unsolvable after normalization. In the free
group on two generators, the empty word solves a two-pair instance and its normalized
image is restricted and solvable. A further instance has two nonempty suffixes with a
nonidentity conjugator and is solved by a nonempty word; its normalized image is also
restricted and solvable.
-/

namespace MathlibExtTest.GroupTheory.GroupGeneralizedPostCorrespondenceGpcpLinearTimeEquivalentRestricted

open MathlibExt.GroupTheory.GroupGeneralizedPostCorrespondenceWanted
open MathlibExt.GroupTheory.WordProblemSolvableShared (Word)

/-- A non-degenerate two-pair instance: two distinct pairs and four nonempty constants. -/
private def testInstance : Instance 2 where
  first := ([(0, true), (1, false)], [(1, true)])
  rest := [([(0, false)], [(0, true), (1, true)])]
  leftPrefix := [(0, true)]
  leftSuffix := [(1, false)]
  rightPrefix := [(0, true), (1, true)]
  rightSuffix := [(1, true)]

/-- A non-degenerate restricted instance: two pairs and a nonempty left prefix, with the
other three constants empty. -/
private def testRestricted : RestrictedInstance 2 where
  val :=
    { first := ([(0, true), (1, false)], [(1, true)])
      rest := [([(0, false)], [(0, true), (1, true)])]
      leftPrefix := [(0, true)]
      leftSuffix := []
      rightPrefix := []
      rightSuffix := [] }
  property := ⟨rfl, rfl, rfl⟩

/-- Identity templates: each output projects the corresponding input. -/
private def testTemplates : Templates where
  left := [(0, true)]
  right := [(1, true)]
  leftPrefix := [(0, true)]
  leftSuffix := [(1, true)]
  rightPrefix := [(2, true)]
  rightSuffix := [(3, true)]

-- The test instance has two pairs.
example : pairCount testInstance = 2 := rfl

-- Substitution into a two-letter template on concrete words.
example : substitute ([(0, true), (1, false)] : Word 2)
    ![([(0, true)] : Word 2), ([(1, true)] : Word 2)] =
    [(0, true), (1, false)] := rfl

-- Identity templates fix the test instance.
example : applyTemplates testTemplates testInstance = testInstance := rfl

-- Identity templates fix the restricted test instance.
example : applyTemplates testTemplates testRestricted.val = testRestricted.val := rfl

-- Pair-count preservation on the test instance.
example : pairCount (applyTemplates testTemplates testInstance) = 2 := rfl

-- The work bound on the identity templates.
example : templateWork testTemplates 2 = 19 := rfl

-- The theorem's forward templates restrict the two-pair instance and preserve its pair count.
-- The universe is fixed since only `ht` is used below.
example : ∃ t : Templates, IsRestricted (applyTemplates t testInstance) ∧
    pairCount (applyTemplates t testInstance) = 2 := by
  obtain ⟨t, u, c, ht, hu, hiff⟩ := gpcp_linearTimeEquivalent_restricted.{0}
  have h2 : pairCount testInstance = 2 := rfl
  exact ⟨t, (ht 2 testInstance).1, (ht 2 testInstance).2.1.trans h2⟩

-- The theorem's reverse templates fix the restricted test instance.
-- The universe is fixed since only `hu` is used below.
example : ∃ u : Templates, applyTemplates u testRestricted.val = testRestricted.val := by
  obtain ⟨t, u, c, ht, hu, hiff⟩ := gpcp_linearTimeEquivalent_restricted.{0}
  exact ⟨u, (hu 2 testRestricted).1⟩

/-- The generator map for the concrete one-generator tests. -/
private def A_conc : Fin 1 → FreeGroup (Fin 1) := FreeGroup.of

/-- A non-restricted solvable instance: equal pairs and matching constants, solved by the
empty word. -/
private def i_sol : Instance 1 where
  first := ([(0, true)], [(0, true)])
  rest := []
  leftPrefix := [(0, true)]
  leftSuffix := []
  rightPrefix := [(0, true)]
  rightSuffix := []

-- The solvable instance is not restricted.
example : ¬ IsRestricted i_sol := by
  simp [IsRestricted, i_sol]

/-- The empty word solves the solvable instance. -/
private theorem sol_witness : gpcp A_conc i_sol := by
  refine ⟨1, ?_⟩
  unfold GroupGeneralizedPostCorrespondence.IsSolution i_sol A_conc
  simp only [← FreeGroup.one_eq_mk, map_one, FreeGroup.mk_eq_of,
    FreeGroup.lift_apply_of]

-- The normalized image of the solvable instance is restricted and solvable.
example : ∃ t : Templates, IsRestricted (applyTemplates t i_sol) ∧
    gpcp A_conc (applyTemplates t i_sol) := by
  obtain ⟨t, u, c, ht, hu, hiff⟩ := gpcp_linearTimeEquivalent_restricted
  exact ⟨t, (ht 1 i_sol).1,
    (hiff _ 1 A_conc (FreeGroup.closure_range_of _) i_sol).mp sol_witness⟩

/-- A non-restricted unsolvable instance: equal pairs with trivial left constants and a
nontrivial right suffix. -/
private def i_unsol : Instance 1 where
  first := ([(0, true)], [(0, true)])
  rest := []
  leftPrefix := []
  leftSuffix := []
  rightPrefix := []
  rightSuffix := [(0, true)]

-- The unsolvable instance is not restricted.
example : ¬ IsRestricted i_unsol := by
  simp [IsRestricted, i_unsol]

/-- The unsolvable instance has no solution: equal pairs force equal evaluations, so the
equation reduces to `X = X * of 0` with `of 0 ≠ 1`. -/
private theorem unsol_proof : ¬ gpcp A_conc i_unsol := by
  rintro ⟨w, hw⟩
  have hLR : (fun j : Fin (i_unsol.rest.length + 1) =>
      FreeGroup.lift A_conc (FreeGroup.mk ((i_unsol.first :: i_unsol.rest)[j].1))) =
      (fun j : Fin (i_unsol.rest.length + 1) =>
      FreeGroup.lift A_conc (FreeGroup.mk ((i_unsol.first :: i_unsol.rest)[j].2))) := by
    have hsub : Subsingleton (Fin (i_unsol.rest.length + 1)) :=
      inferInstanceAs (Subsingleton (Fin 1))
    funext j
    have hj : j = 0 := @Subsingleton.elim _ hsub _ _
    subst hj
    rfl
  unfold GroupGeneralizedPostCorrespondence.IsSolution at hw
  rw [hLR] at hw
  have ha1 : FreeGroup.lift A_conc (FreeGroup.mk i_unsol.leftPrefix) = 1 := by
    unfold i_unsol A_conc
    simp only [← FreeGroup.one_eq_mk, map_one]
  have hb1 : FreeGroup.lift A_conc (FreeGroup.mk i_unsol.leftSuffix) = 1 := by
    unfold i_unsol A_conc
    simp only [← FreeGroup.one_eq_mk, map_one]
  have ha2 : FreeGroup.lift A_conc (FreeGroup.mk i_unsol.rightPrefix) = 1 := by
    unfold i_unsol A_conc
    simp only [← FreeGroup.one_eq_mk, map_one]
  have hb2 : FreeGroup.lift A_conc (FreeGroup.mk i_unsol.rightSuffix) =
      FreeGroup.of 0 := by
    unfold i_unsol A_conc
    simp only [FreeGroup.mk_eq_of, FreeGroup.lift_apply_of]
  rw [ha1, hb1, ha2, hb2, one_mul, mul_one] at hw
  have hcancel : (1 : FreeGroup (Fin 1)) = FreeGroup.of 0 := by
    have hmul : FreeGroup.lift (fun j : Fin (i_unsol.rest.length + 1) =>
          FreeGroup.lift A_conc (FreeGroup.mk
            ((i_unsol.first :: i_unsol.rest)[j].2))) w * 1 =
        FreeGroup.lift (fun j : Fin (i_unsol.rest.length + 1) =>
          FreeGroup.lift A_conc (FreeGroup.mk
            ((i_unsol.first :: i_unsol.rest)[j].2))) w * FreeGroup.of 0 := by
      rw [mul_one]
      exact hw
    exact mul_left_cancel hmul
  exact FreeGroup.of_ne_one 0 hcancel.symm

-- The normalized image of the unsolvable instance is restricted and unsolvable.
example : ∃ t : Templates, IsRestricted (applyTemplates t i_unsol) ∧
    ¬ gpcp A_conc (applyTemplates t i_unsol) := by
  obtain ⟨t, u, c, ht, hu, hiff⟩ := gpcp_linearTimeEquivalent_restricted
  refine ⟨t, (ht 1 i_unsol).1, ?_⟩
  intro hnorm
  exact unsol_proof ((hiff _ 1 A_conc (FreeGroup.closure_range_of _) i_unsol).mpr hnorm)

/-- The generator map for the concrete two-generator tests. -/
private def A_2 : Fin 2 → FreeGroup (Fin 2) := FreeGroup.of

/-- A two-pair solvable instance over two generators: equal pairs and matching constants,
solved by the empty word. -/
private def i_sol2 : Instance 2 where
  first := ([(0, true)], [(0, true)])
  rest := [([(1, true)], [(1, true)])]
  leftPrefix := [(0, true)]
  leftSuffix := []
  rightPrefix := [(0, true)]
  rightSuffix := []

-- The two-pair instance is not restricted.
example : ¬ IsRestricted i_sol2 := by
  simp [IsRestricted, i_sol2]

/-- The empty word solves the two-pair instance. -/
private theorem sol2_witness : gpcp A_2 i_sol2 := by
  refine ⟨1, ?_⟩
  unfold GroupGeneralizedPostCorrespondence.IsSolution i_sol2 A_2
  simp only [← FreeGroup.one_eq_mk, map_one, FreeGroup.mk_eq_of,
    FreeGroup.lift_apply_of]

-- The normalized image of the two-pair solvable instance is restricted and solvable.
example : ∃ t : Templates, IsRestricted (applyTemplates t i_sol2) ∧
    gpcp A_2 (applyTemplates t i_sol2) := by
  obtain ⟨t, u, c, ht, hu, hiff⟩ := gpcp_linearTimeEquivalent_restricted
  exact ⟨t, (ht 2 i_sol2).1,
    (hiff _ 2 A_2 (FreeGroup.closure_range_of _) i_sol2).mp sol2_witness⟩

/-- A solvable instance with two distinct nonempty suffixes. -/
private def i_suffix : Instance 2 where
  first := ([(0, false), (1, true)], [(0, true), (1, false)])
  rest := []
  leftPrefix := [(0, true)]
  leftSuffix := [(0, true)]
  rightPrefix := [(1, true)]
  rightSuffix := [(1, true)]

example : i_suffix.leftSuffix ≠ [] ∧ i_suffix.rightSuffix ≠ [] := by
  simp [i_suffix]

example : FreeGroup.lift A_2 (FreeGroup.mk i_suffix.leftSuffix) *
    (FreeGroup.lift A_2 (FreeGroup.mk i_suffix.rightSuffix))⁻¹ ≠ 1 := by
  simp [i_suffix, A_2, FreeGroup.lift_mk, mul_inv_eq_one,
    FreeGroup.of_injective.eq_iff]

example : (FreeGroup.of 0 : FreeGroup (Fin 1)) ≠ 1 :=
  FreeGroup.of_ne_one 0

/-- The first pair solves the instance with nonempty suffixes. -/
private theorem suffix_witness : gpcp A_2 i_suffix := by
  refine ⟨FreeGroup.of (0 : Fin 1), ?_⟩
  unfold GroupGeneralizedPostCorrespondence.IsSolution i_suffix A_2
  rw [FreeGroup.lift_apply_of, FreeGroup.lift_apply_of]
  simp [FreeGroup.lift_mk, mul_assoc]

example : ∃ t : Templates, IsRestricted (applyTemplates t i_suffix) ∧
    gpcp A_2 (applyTemplates t i_suffix) := by
  obtain ⟨t, u, c, ht, hu, hiff⟩ := gpcp_linearTimeEquivalent_restricted
  exact ⟨t, (ht 2 i_suffix).1,
    (hiff _ 2 A_2 (FreeGroup.closure_range_of _) i_suffix).mp suffix_witness⟩

end MathlibExtTest.GroupTheory.GroupGeneralizedPostCorrespondenceGpcpLinearTimeEquivalentRestricted
