/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Category.ModuleCat.HomologyCoverageNaturality
public import MathlibExtTest.Algebra.Homology.ShortComplex.HomologyEpicCoverageZModSixTests

/-!
# Coefficient naturality of the original ZMod6 cycle and boundary lifts

The original multiplication3 joint cover is transported through every
multiplication-n short-complex map. The native commuting square carries
its source cycle and actual boundary coefficient together. On the cycle
represented by (1,0), coefficient2 gives boundary4 and coefficient3 gives
boundary0. The same original homology classes have their native scalar
readers, and the monic multiplication3 homology map supplies transported
boundary-detection lifts through the existing sharp criterion.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex
open MathlibExtTest.HomologyCoverageZModSix

namespace MathlibExtTest.HomologyCoverageScalarNaturality

theorem scalar_commute (n : ℕ) :
    scalarMap 3 ≫ scalarMap n = scalarMap n ≫ scalarMap 3 := by
  apply ShortComplex.hom_ext
  · change ((3 : ℕ) • 𝟙 M) ≫ (n • 𝟙 M) = (n • 𝟙 M) ≫ ((3 : ℕ) • 𝟙 M)
    simp only [Preadditive.nsmul_comp, Preadditive.comp_nsmul,
      Category.id_comp, Category.comp_id, smul_smul, Nat.mul_comm]
  · change ((3 : ℕ) • 𝟙 P) ≫ (n • 𝟙 P) = (n • 𝟙 P) ≫ ((3 : ℕ) • 𝟙 P)
    simp only [Preadditive.nsmul_comp, Preadditive.comp_nsmul,
      Category.id_comp, Category.comp_id, smul_smul, Nat.mul_comm]
  · change ((3 : ℕ) • 𝟙 M) ≫ (n • 𝟙 M) = (n • 𝟙 M) ≫ ((3 : ℕ) • 𝟙 M)
    simp only [Preadditive.nsmul_comp, Preadditive.comp_nsmul,
      Category.id_comp, Category.comp_id, smul_smul, Nat.mul_comm]

theorem cyclesMap_scalar_nsmul (n : ℕ) (z : S.cycles) :
    cyclesMap (scalarMap n) z = n • z := by
  apply (ModuleCat.mono_iff_injective S.iCycles).mp inferInstance
  change cycleValue (cyclesMap (scalarMap n) z) = S.iCycles (n • z)
  rw [cycleValue_scalar]
  change n • S.iCycles.hom z = S.iCycles.hom (n • z)
  rw [map_nsmul]

theorem scalarMap_first_apply (n : ℕ) (b : R) :
    (scalarMap n).τ₁ b = n • b := by
  change (n • (LinearMap.id : R →ₗ[ℤ] R)) b = _
  rw [LinearMap.smul_apply, LinearMap.id_apply]

/-- This is the original lift transported by an actual noninvertible
coefficient square, not a supplied transported witness. -/
theorem scalar_lift_square (n : ℕ) (z : S.cycles) :
    cyclesMap (scalarMap 3) (cyclesMap (scalarMap n) z) +
        S.toCycles ((scalarMap n).τ₁ ((2 : R) * (cycleValue z).1)) =
      cyclesMap (scalarMap n) z :=
  cycle_boundary_lift_naturality (scalarMap 3) (scalarMap 3)
    (scalarMap n) (scalarMap n) (scalar_commute n)
    z ((2 : R) * (cycleValue z).1) z (scalar_three_cycle_boundary z)

/-- The same actual square rescales both the cycle and its original boundary. -/
theorem scalar_lift_rescaled (n : ℕ) (z : S.cycles) :
    cyclesMap (scalarMap 3) (n • z) +
        S.toCycles (n • ((2 : R) * (cycleValue z).1)) = n • z := by
  simpa only [cyclesMap_scalar_nsmul, scalarMap_first_apply] using scalar_lift_square n z

abbrev originalCycleA : S.cycles := cycle (1, 0) (by rw [g_apply]; simp)

theorem coefficient_two_lift_A :
    cyclesMap (scalarMap 3) (cyclesMap (scalarMap 2) originalCycleA) +
        S.toCycles (4 : R) = cyclesMap (scalarMap 2) originalCycleA := by
  have h := scalar_lift_square 2 originalCycleA
  have hb : (scalarMap 2).τ₁ ((2 : R) * (cycleValue originalCycleA).1) = 4 := by
    simpa only [scalarMap_first_apply, originalCycleA, cycle_value] using
      (by decide : (2 : ℕ) • ((2 : R) * 1) = 4)
  rw [hb] at h
  exact h

theorem coefficient_three_lift_A :
    cyclesMap (scalarMap 3) (cyclesMap (scalarMap 3) originalCycleA) +
        S.toCycles (0 : R) = cyclesMap (scalarMap 3) originalCycleA := by
  have h := scalar_lift_square 3 originalCycleA
  have hb : (scalarMap 3).τ₁ ((2 : R) * (cycleValue originalCycleA).1) = 0 := by
    simpa only [scalarMap_first_apply, originalCycleA, cycle_value] using
      (by decide : (3 : ℕ) • ((2 : R) * 1) = 0)
  rw [hb] at h
  exact h

/-- The native homology projection retains the actual coefficient map on all classes. -/
theorem homology_coefficient_nsmul (n : ℕ) (x : S.homology) :
    homologyMap (scalarMap n) x = n • x := by
  obtain ⟨z, hz⟩ := (ModuleCat.epi_iff_surjective S.homologyπ).mp inferInstance x
  have h := congrArg (fun a : S.cycles ⟶ S.homology => a z)
    (homologyπ_naturality (scalarMap n))
  change homologyMap (scalarMap n) (S.homologyπ z) =
    S.homologyπ (cyclesMap (scalarMap n) z) at h
  rw [cyclesMap_scalar_nsmul] at h
  change homologyMap (scalarMap n) (S.homologyπ z) = S.homologyπ.hom (n • z) at h
  rw [map_nsmul, hz] at h
  exact h

theorem homologyReader_coefficient (n : ℕ) (x : S.homology) :
    homologyReader (homologyMap (scalarMap n) x) = n • homologyReader x := by
  rw [homology_coefficient_nsmul]
  change homologyReader.hom (n • x) = n • homologyReader.hom x
  simp only [map_nsmul]

theorem coefficient_two_classA_read :
    homologyReader (homologyMap (scalarMap 2) classA) = (0, 0) := by
  simpa only [homologyReader_coefficient, classA_read] using
    (by decide : (2 : ℕ) • ((1, 0) : ZMod 2 × ZMod 2) = (0, 0))

theorem coefficient_three_classB_read :
    homologyReader (homologyMap (scalarMap 3) classB) = (0, 1) := by
  simpa only [homologyReader_coefficient, classB_read] using
    (by decide : (3 : ℕ) • ((0, 1) : ZMod 2 × ZMod 2) = (0, 1))

/-- The computed monicity of H(scalar3) supplies an original detected
boundary lift and its actual coefficient-n transport. No homology Iso
or lift is supplied by the caller. -/
theorem detected_boundary_lift_square (n : ℕ) (z : S.cycles) (b : R)
    (h : cyclesMap (scalarMap 3) z = S.toCycles b) :
    ∃ a : R, S.toCycles a = z ∧
      S.toCycles ((scalarMap n).τ₁ a) = cyclesMap (scalarMap n) z ∧
      cyclesMap (scalarMap 3) (cyclesMap (scalarMap n) z) =
        S.toCycles ((scalarMap n).τ₁ b) := by
  letI : IsIso (homologyMap (scalarMap 3)) := scalar_three_homology_isIso
  exact cycle_boundary_detection_lift_naturality (scalarMap 3) (scalarMap 3)
    (scalarMap n) (scalarMap n) (scalar_commute n) z b h

end MathlibExtTest.HomologyCoverageScalarNaturality
