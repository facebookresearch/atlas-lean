/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Category.ModuleCat.HomologyCoverageComposition
public import MathlibExtTest.Algebra.Homology.ShortComplex.HomologyCoverageScalarNaturalityTests

/-!
# Actual coefficient composition on the original ZMod6 classes

The original scalar-m and scalar-n short-complex maps compose to scalar-(n*m).
Their cycle maps, boundary components and homology maps retain that same
composition. The original cycle-boundary lift is transported twice and
agrees with the direct composite coefficient's prescribed values.

For 2 followed by 3, the actual composite 6 kills the original nonzero classA.
For 3 followed by 3, the actual composite 9 preserves the original nonzero
classB. Both two-stage lift boundaries are computed as 0. A detected
boundary lift transports through both stages using only the original
computed monicity of H(scalar3), with no new homology model or Iso factory.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex
open MathlibExtTest.HomologyCoverageZModSix
open MathlibExtTest.HomologyCoverageScalarNaturality

namespace MathlibExtTest.HomologyCoverageCoefficientComposition

theorem scalarMap_comp (m n : ℕ) : scalarMap m ≫ scalarMap n = scalarMap (n * m) := by
  apply ShortComplex.hom_ext
  · change (m • 𝟙 M) ≫ (n • 𝟙 M) = (n * m) • 𝟙 M
    simp only [Preadditive.nsmul_comp, Preadditive.comp_nsmul,
      Category.id_comp, Category.comp_id, smul_smul, Nat.mul_comm]
  · change (m • 𝟙 P) ≫ (n • 𝟙 P) = (n * m) • 𝟙 P
    simp only [Preadditive.nsmul_comp, Preadditive.comp_nsmul,
      Category.id_comp, Category.comp_id, smul_smul, Nat.mul_comm]
  · change (m • 𝟙 M) ≫ (n • 𝟙 M) = (n * m) • 𝟙 M
    simp only [Preadditive.nsmul_comp, Preadditive.comp_nsmul,
      Category.id_comp, Category.comp_id, smul_smul, Nat.mul_comm]

theorem cycles_coefficient_comp (m n : ℕ) (z : S.cycles) :
    cyclesMap (scalarMap n) (cyclesMap (scalarMap m) z) =
      cyclesMap (scalarMap (n * m)) z := by
  have h := congrArg (fun f : S.cycles ⟶ S.cycles => f z)
    (cyclesMap_comp (scalarMap m) (scalarMap n))
  rw [scalarMap_comp] at h
  exact h.symm

theorem boundary_coefficient_comp (m n : ℕ) (b : R) :
    (scalarMap n).τ₁ ((scalarMap m).τ₁ b) = (scalarMap (n * m)).τ₁ b :=
  congrArg (fun f : S ⟶ S => f.τ₁ b) (scalarMap_comp m n)

theorem homology_coefficient_comp (m n : ℕ) (x : S.homology) :
    homologyMap (scalarMap n) (homologyMap (scalarMap m) x) =
      homologyMap (scalarMap (n * m)) x := by
  have h := congrArg (fun f : S.homology ⟶ S.homology => f x)
    (homologyMap_comp (scalarMap m) (scalarMap n))
  rw [scalarMap_comp] at h
  exact h.symm

/-- The two actual coefficient squares retain the same original lift. -/
theorem scalar_lift_iterated (m n : ℕ) (z : S.cycles) :
    cyclesMap (scalarMap 3) (cyclesMap (scalarMap n) (cyclesMap (scalarMap m) z)) +
        S.toCycles ((scalarMap n).τ₁
          ((scalarMap m).τ₁ ((2 : R) * (cycleValue z).1))) =
      cyclesMap (scalarMap n) (cyclesMap (scalarMap m) z) :=
  cycle_boundary_lift_naturality_comp (scalarMap 3) (scalarMap 3) (scalarMap 3)
    (scalarMap m) (scalarMap n) (scalarMap m) (scalarMap n)
    (scalar_commute m) (scalar_commute n)
    z ((2 : R) * (cycleValue z).1) z (scalar_three_cycle_boundary z)

/-- The direct composite has exactly the two-stage cycle and boundary values. -/
theorem scalar_lift_composite (m n : ℕ) (z : S.cycles) :
    cyclesMap (scalarMap 3) (cyclesMap (scalarMap (n * m)) z) +
        S.toCycles ((scalarMap (n * m)).τ₁ ((2 : R) * (cycleValue z).1)) =
      cyclesMap (scalarMap (n * m)) z := by
  simpa only [cycles_coefficient_comp, boundary_coefficient_comp] using
    scalar_lift_iterated m n z

theorem two_then_three_lift_A :
    cyclesMap (scalarMap 3)
        (cyclesMap (scalarMap 3) (cyclesMap (scalarMap 2) originalCycleA)) +
        S.toCycles (0 : R) =
      cyclesMap (scalarMap 3) (cyclesMap (scalarMap 2) originalCycleA) := by
  have h := scalar_lift_iterated 2 3 originalCycleA
  have hb : (scalarMap 3).τ₁
      ((scalarMap 2).τ₁ ((2 : R) * (cycleValue originalCycleA).1)) = 0 := by
    simpa only [boundary_coefficient_comp, scalarMap_first_apply,
      originalCycleA, cycle_value] using
      (by decide : (6 : ℕ) • ((2 : R) * 1) = 0)
  rw [hb] at h
  exact h

theorem three_then_three_lift_A :
    cyclesMap (scalarMap 3)
        (cyclesMap (scalarMap 3) (cyclesMap (scalarMap 3) originalCycleA)) +
        S.toCycles (0 : R) =
      cyclesMap (scalarMap 3) (cyclesMap (scalarMap 3) originalCycleA) := by
  have h := scalar_lift_iterated 3 3 originalCycleA
  have hb : (scalarMap 3).τ₁
      ((scalarMap 3).τ₁ ((2 : R) * (cycleValue originalCycleA).1)) = 0 := by
    simpa only [boundary_coefficient_comp, scalarMap_first_apply,
      originalCycleA, cycle_value] using
      (by decide : (9 : ℕ) • ((2 : R) * 1) = 0)
  rw [hb] at h
  exact h

theorem homology_six_classA_zero : homologyMap (scalarMap 6) classA = 0 := by
  calc
    _ = homologyMap (scalarMap 3) (homologyMap (scalarMap 2) classA) :=
      (homology_coefficient_comp 2 3 classA).symm
    _ = 0 := by simp only [scalar_two_homology_zero, map_zero]

theorem homology_nine_classB_fixed : homologyMap (scalarMap 9) classB = classB := by
  calc
    _ = homologyMap (scalarMap 3) (homologyMap (scalarMap 3) classB) :=
      (homology_coefficient_comp 3 3 classB).symm
    _ = classB := by simp only [scalar_three_homology_id]

theorem two_three_classA_read :
    homologyReader (homologyMap (scalarMap 3) (homologyMap (scalarMap 2) classA)) = 0 := by
  rw [homology_coefficient_comp, homology_six_classA_zero, map_zero]

theorem three_three_classB_read :
    homologyReader (homologyMap (scalarMap 3) (homologyMap (scalarMap 3) classB)) = (0, 1) := by
  rw [homology_coefficient_comp, homology_nine_classB_fixed, classB_read]

theorem nine_preserves_nonzero_original_class :
    homologyMap (scalarMap 9) classB = classB ∧ classB ≠ 0 :=
  ⟨homology_nine_classB_fixed, classB_ne_zero⟩

/-- The original monic H(scalar3) supplies one detected boundary witness,
whose two actual coefficient transports satisfy the final condition. -/
theorem detected_lift_iterated (m n : ℕ) (z : S.cycles) (b : R)
    (h : cyclesMap (scalarMap 3) z = S.toCycles b) :
    ∃ a : R, S.toCycles a = z ∧
      S.toCycles ((scalarMap n).τ₁ ((scalarMap m).τ₁ a)) =
        cyclesMap (scalarMap n) (cyclesMap (scalarMap m) z) ∧
      cyclesMap (scalarMap 3) (cyclesMap (scalarMap n) (cyclesMap (scalarMap m) z)) =
        S.toCycles ((scalarMap n).τ₁ ((scalarMap m).τ₁ b)) := by
  letI : IsIso (homologyMap (scalarMap 3)) := scalar_three_homology_isIso
  exact cycle_boundary_detection_lift_naturality_comp
    (scalarMap 3) (scalarMap 3) (scalarMap 3)
    (scalarMap m) (scalarMap n) (scalarMap m) (scalarMap n)
    (scalar_commute m) (scalar_commute n) z b h

end MathlibExtTest.HomologyCoverageCoefficientComposition
