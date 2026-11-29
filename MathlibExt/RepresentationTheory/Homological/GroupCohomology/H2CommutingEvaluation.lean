/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Evaluating second cohomology on commuting group elements

For a G-representation A and commuting elements g,h that act trivially on A, the difference
z(g,h)-z(h,g) kills every two-coboundary. It therefore defines a linear evaluation H²(G,A)→A.
The action condition is required only for g and h. The map can detect nonzero classes without
choosing a global presentation of H² or assuming that G is commutative.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
open CategoryTheory

namespace groupCohomology

universe u
variable {k G : Type u} [CommRing k] [Group G]

/-- The ordered antisymmetric value of a binary cocycle at a pair of group elements. -/
def commutingPairCycleEvaluation (A : Rep k G) (g h : G) : cocycles₂ A →ₗ[k] A where
  toFun z := z (g, h) - z (h, g)
  map_add' z w := by
    change (z (g, h) + w (g, h)) - (z (h, g) + w (h, g)) =
      (z (g, h) - z (h, g)) + (w (g, h) - w (h, g))
    abel
  map_smul' r z := by
    change r • z (g, h) - r • z (h, g) = r • (z (g, h) - z (h, g))
    exact (smul_sub r _ _).symm

/-- A coboundary has equal ordered values when the pair commutes and fixes coefficients. -/
theorem commutingPairCycleEvaluation_eq_zero_of_H2π_eq_zero
    (A : Rep k G) (g h : G) (hgh : Commute g h)
    (hg : ∀ a : A, A.ρ g a = a) (hh : ∀ a : A, A.ρ h a = a)
    (z : cocycles₂ A) (hz : H2π A z = 0) :
    commutingPairCycleEvaluation A g h z = 0 := by
  obtain ⟨b, hb⟩ := (H2π_eq_zero_iff z).1 hz
  have h₁ := congrFun hb (g, h)
  have h₂ := congrFun hb (h, g)
  change z (g, h) - z (h, g) = 0
  rw [← h₁, ← h₂]
  change A.ρ g (b h) - b (g * h) + b g -
    (A.ρ h (b g) - b (h * g) + b h) = 0
  rw [hg, hh, hgh.eq]
  abel

/-- Antisymmetric evaluation on H² at a commuting pair fixing the coefficient representation. -/
def H2CommutingEvaluation (A : Rep k G) (g h : G) (hgh : Commute g h)
    (hg : ∀ a : A, A.ρ g a = a) (hh : ∀ a : A, A.ρ h a = a) : H2 A →ₗ[k] A :=
  (H2π A).hom.liftOfSurjective
    ((ModuleCat.epi_iff_surjective _).1 inferInstance)
    ⟨commutingPairCycleEvaluation A g h, fun z hz => by
      rw [LinearMap.mem_ker] at hz ⊢
      exact commutingPairCycleEvaluation_eq_zero_of_H2π_eq_zero A g h hgh hg hh z hz⟩

/-- Evaluation of a represented H² class uses the original ordered cocycle values. -/
@[simp]
theorem H2CommutingEvaluation_H2π
    (A : Rep k G) (g h : G) (hgh : Commute g h)
    (hg : ∀ a : A, A.ρ g a = a) (hh : ∀ a : A, A.ρ h a = a)
    (z : cocycles₂ A) :
    H2CommutingEvaluation A g h hgh hg hh (H2π A z) = z (g, h) - z (h, g) :=
  LinearMap.equivOfSurjective_apply _ _

/-- A nonzero commuting-pair value certifies that its cohomology class is nonzero. -/
theorem H2π_ne_zero_of_commutingPairEvaluation_ne_zero
    (A : Rep k G) (g h : G) (hgh : Commute g h)
    (hg : ∀ a : A, A.ρ g a = a) (hh : ∀ a : A, A.ρ h a = a)
    (z : cocycles₂ A) (hz : z (g, h) - z (h, g) ≠ 0) : H2π A z ≠ 0 := by
  intro hc
  have he := commutingPairCycleEvaluation_eq_zero_of_H2π_eq_zero A g h hgh hg hh z hc
  exact hz he

/-- Coefficient morphisms commute with commuting-pair evaluation of H² classes. -/
theorem H2CommutingEvaluation_naturality
    {A B : Rep k G} (φ : A ⟶ B) (g h : G) (hgh : Commute g h)
    (hgA : ∀ a : A, A.ρ g a = a) (hhA : ∀ a : A, A.ρ h a = a)
    (hgB : ∀ b : B, B.ρ g b = b) (hhB : ∀ b : B, B.ρ h b = b)
    (x : H2 A) :
    H2CommutingEvaluation B g h hgh hgB hhB
        ((map (MonoidHom.id G) φ 2).hom x) =
      φ.hom (H2CommutingEvaluation A g h hgh hgA hhA x) := by
  induction x using H2_induction_on with
  | h z =>
    rw [H2π_comp_map_apply, H2CommutingEvaluation_H2π, H2CommutingEvaluation_H2π]
    have hz := coe_mapCocycles₂ (MonoidHom.id G) φ z
    change (mapCocycles₂ (MonoidHom.id G) φ z) (g, h) -
      (mapCocycles₂ (MonoidHom.id G) φ z) (h, g) = φ.hom (z (g, h) - z (h, g))
    rw [show (mapCocycles₂ (MonoidHom.id G) φ z) (g, h) = φ.hom (z (g, h)) from
      congrFun hz (g, h)]
    rw [show (mapCocycles₂ (MonoidHom.id G) φ z) (h, g) = φ.hom (z (h, g)) from
      congrFun hz (h, g)]
    exact (map_sub φ.hom _ _).symm

end groupCohomology
