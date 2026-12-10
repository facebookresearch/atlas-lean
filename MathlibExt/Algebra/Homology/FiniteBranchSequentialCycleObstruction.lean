/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.LinearAlgebra.FiniteBranchBackwardLifts
public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialLimOne
public import MathlibExt.CategoryTheory.Limits.AbFanElements
public import Mathlib.Algebra.Category.Grp.Limits

/-!
# Actual sequential cycles and incompatible finite roots

The shared-root finite-branch linear map defines a native inverse functor
of abelian groups. Its original sequential difference is injective. Each
finite set of its equations nevertheless has a solution with the same
nonzero zeroth coordinate. The elements belong to the actual chosen
sequential product and the equations use its native coordinate maps.

This module supplies the exact sequential compatibility obstruction. A
spectral-sequence or Cartan–Eilenberg realization requires further proof.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace LinearMap.FiniteBranchBackwardLifts

variable (k : Type u) [Field k]

/-- The actual native inverse tower of the existing finite-branch map. -/
def branchTower : ℕᵒᵖ ⥤ Ab.{u} :=
  Functor.ofOpSequence (X := fun _ => AddCommGrpCat.of (Space k))
    (fun _ => AddCommGrpCat.ofHom (step k).toAddMonoidHom)

/-- The original chosen-product coordinate of the native branch tower. -/
abbrev branchTowerProjection (n : ℕ) :
    sequentialProduct (branchTower k) ⟶ AddCommGrpCat.of (Space k) :=
  Pi.π (fun n : ℕ => (branchTower k).obj (op n)) n

/-- The native sequential difference has the original `1−step` sign. -/
theorem branchTower_difference_projection (n : ℕ) :
    sequentialDifference (branchTower k) ≫ branchTowerProjection k n =
      branchTowerProjection k n - branchTowerProjection k (n + 1) ≫
        AddCommGrpCat.ofHom (step k).toAddMonoidHom := by
  simpa only [branchTower, Functor.ofOpSequence_map_homOfLE_succ] using
    sequentialDifference_π (branchTower k) n

/-- The actual chosen product difference is injective: a global cycle
would be a compatible infinite backward chain on the original finite
branches, and every coordinate of that chain is zero. -/
theorem branchTower_difference_injective :
    Function.Injective (sequentialDifference (branchTower k)) := by
  intro x y hxy
  let z := x - y
  have hz : sequentialDifference (branchTower k) z = 0 := by
    change (sequentialDifference (branchTower k)).hom (x - y) = 0
    rw [map_sub, hxy, sub_self]
  let v (n : ℕ) : Space k := branchTowerProjection k n z
  have hv (n : ℕ) : step k (v (n + 1)) = v n := by
    have h := ConcreteCategory.congr_hom (branchTower_difference_projection k n) z
    change branchTowerProjection k n (sequentialDifference (branchTower k) z) =
      v n - step k (v (n + 1)) at h
    rw [hz, map_zero] at h
    exact (sub_eq_zero.mp h.symm).symm
  have hzero : z = 0 := Fan.IsLimit.ab_element_ext
    (productIsProduct (fun n : ℕ => (branchTower k).obj (op n))) (by
      intro n
      change branchTowerProjection k n z = branchTowerProjection k n 0
      rw [map_zero]
      exact backwardChain_zero k v hv n)
  exact sub_eq_zero.mp hzero

/-- The kernel of the original native sequential difference is zero. -/
theorem branchTower_difference_kernel_isZero :
    IsZero (kernel (sequentialDifference (branchTower k))) := by
  letI : Mono (sequentialDifference (branchTower k)) :=
    (AddCommGrpCat.mono_iff_injective _).mpr (branchTower_difference_injective k)
  exact isZero_kernel_of_mono _

/-- The actual native inverse-limit object is zero through its original
kernel comparison, without an assumed vanishing or a chosen limit model. -/
theorem branchTower_limit_isZero : IsZero (limit (branchTower k)) :=
  (branchTower_difference_kernel_isZero k).of_iso (sequentialLimitKernelIso (branchTower k))

/-- Every finite prefix of the actual difference equations has a
solution in the same chosen product with the given shared root. -/
theorem branchTower_difference_finite_root_solutions (r : ℕ) (a : k) :
    ∃ x : sequentialProduct (branchTower k),
      branchTowerProjection k 0 x = root k a ∧
        ∀ n : ℕ, n < r → branchTowerProjection k n (sequentialDifference (branchTower k) x) = 0 := by
  let v (n : ℕ) : Space k :=
    if hn : n ≤ r then finiteLift k r a ⟨n, by omega⟩ else 0
  obtain ⟨x, hx⟩ := Fan.IsLimit.ab_exists_element
    (productIsProduct (fun n : ℕ => (branchTower k).obj (op n))) v
  refine ⟨x, ?_, ?_⟩
  · change branchTowerProjection k 0 x = root k a
    rw [hx 0]
    dsimp only [v]
    rw [dif_pos (Nat.zero_le r)]
    exact finiteLift_zero k r a
  · intro n hn
    have h := ConcreteCategory.congr_hom (branchTower_difference_projection k n) x
    change branchTowerProjection k n (sequentialDifference (branchTower k) x) =
      branchTowerProjection k n x - step k (branchTowerProjection k (n + 1) x) at h
    rw [hx n, hx (n + 1)] at h
    have hv : step k (v (n + 1)) = v n := by
      dsimp only [v]
      rw [dif_pos (by omega), dif_pos (by omega)]
      exact finiteLift_step k r a ⟨n, hn⟩
    rw [hv, sub_self] at h
    exact h

/-- A nonzero shared root has no global cycle solution for that same
actual difference, despite its compatible solutions at every finite prefix. -/
theorem branchTower_difference_no_global_root_solution (a : k) (ha : a ≠ 0) :
    ¬ ∃ x : sequentialProduct (branchTower k),
      branchTowerProjection k 0 x = root k a ∧ sequentialDifference (branchTower k) x = 0 := by
  rintro ⟨x, hx, hd⟩
  have hx₀ : x = 0 := branchTower_difference_injective k (by
    simpa only [map_zero] using hd)
  rw [hx₀, map_zero] at hx
  exact ha (congrArg Prod.fst hx.symm)

end LinearMap.FiniteBranchBackwardLifts
