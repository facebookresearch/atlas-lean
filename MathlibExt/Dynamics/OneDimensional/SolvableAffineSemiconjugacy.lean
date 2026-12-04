/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Group.End
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.Solvable

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Basic.Real.Embedding
import Mathlib.Dynamics.Circle.RotationNumber.TranslationNumber
import Mathlib.GroupTheory.Transfer
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Order.CountableDenseLinearOrder
import Mathlib.Order.Interval.Set.IsoIoo
import Mathlib.SetTheory.Cardinal.Free

/-!
# Affine models for C¹ interval actions of virtually solvable groups

This module copies Theorem A (page 3) from this repository's formalization of
Joaquín Brum, Nicolás Matte Bon, Cristóbal Rivas and Michele Triestino's paper
*Solvable groups and affine actions on the line* (arXiv:2209.00091v2),
`FormalizedPapers/Dynamics/BrumMatteBonRivasTriestino2024/AffineActions/Basic.lean`.
The producer of the supplied legacy proof is unverified.

The semiconjugacy convention is that of Definition 2.1 of the paper.
The map is weakly monotone and equivariant on the open interval.
In the abelian case it may be discontinuous or fail to be surjective.
-/

namespace SolvableAffineSemiconjugacy

private abbrev ClosedUnitInterval := Set.Icc (0 : ℝ) 1

private abbrev OpenUnitInterval := Set.Ioo (0 : ℝ) 1

namespace IntervalAction

private lemma orderIso_left (f : ClosedUnitInterval ≃o ClosedUnitInterval) :
    f ⟨0, le_rfl, zero_le_one⟩ = ⟨0, le_rfl, zero_le_one⟩ := by
  apply Subtype.ext
  apply le_antisymm
  · have h : (⟨0, le_rfl, zero_le_one⟩ : ClosedUnitInterval) ≤
        f.symm ⟨0, le_rfl, zero_le_one⟩ := (f.symm _).property.1
    have hf := f.monotone h
    rw [f.apply_symm_apply] at hf
    exact hf
  · exact (f _).property.1

private lemma orderIso_right (f : ClosedUnitInterval ≃o ClosedUnitInterval) :
    f ⟨1, zero_le_one, le_rfl⟩ = ⟨1, zero_le_one, le_rfl⟩ := by
  apply Subtype.ext
  apply le_antisymm
  · exact (f _).property.2
  · have h : f.symm ⟨1, zero_le_one, le_rfl⟩ ≤
        (⟨1, zero_le_one, le_rfl⟩ : ClosedUnitInterval) := (f.symm _).property.2
    have hf := f.monotone h
    rw [f.apply_symm_apply] at hf
    exact hf

private lemma orderIso_interior (f : ClosedUnitInterval ≃o ClosedUnitInterval)
    (x : ClosedUnitInterval) (hx₀ : 0 < (x : ℝ)) (hx₁ : (x : ℝ) < 1) :
    0 < (f x : ℝ) ∧ (f x : ℝ) < 1 := by
  constructor
  · have h : f ⟨0, le_rfl, zero_le_one⟩ < f x := f.strictMono hx₀
    rw [orderIso_left] at h
    exact h
  · have h : f x < f ⟨1, zero_le_one, le_rfl⟩ := f.strictMono hx₁
    rw [orderIso_right] at h
    exact h

private def interiorOrderIso (f : ClosedUnitInterval ≃o ClosedUnitInterval) :
    OpenUnitInterval ≃o OpenUnitInterval where
  toFun x := ⟨f ⟨x, x.property.1.le, x.property.2.le⟩,
    orderIso_interior f _ x.property.1 x.property.2⟩
  invFun x := ⟨f.symm ⟨x, x.property.1.le, x.property.2.le⟩,
    orderIso_interior f.symm _ x.property.1 x.property.2⟩
  left_inv x := by
    apply Subtype.ext
    change (f.symm (f ⟨x, x.property.1.le, x.property.2.le⟩) : ℝ) = x
    rw [f.symm_apply_apply]
  right_inv x := by
    apply Subtype.ext
    change (f (f.symm ⟨x, x.property.1.le, x.property.2.le⟩) : ℝ) = x
    rw [f.apply_symm_apply]
  map_rel_iff' := by
    intro x y
    exact f.le_iff_le

private def interiorAction {G : Type*} [Group G]
    (φ : G →* (ClosedUnitInterval ≃o ClosedUnitInterval)) :
    G →* (OpenUnitInterval ≃o OpenUnitInterval) where
  toFun g := interiorOrderIso (φ g)
  map_one' := by
    ext x
    change (φ 1 ⟨x, x.property.1.le, x.property.2.le⟩ : ℝ) = x
    rw [φ.map_one]
    rfl
  map_mul' g k := by
    ext x
    change (φ (g * k) ⟨x, x.property.1.le, x.property.2.le⟩ : ℝ) =
      (φ g (φ k ⟨x, x.property.1.le, x.property.2.le⟩) : ℝ)
    rw [φ.map_mul]
    rfl

private noncomputable def extend (f : ClosedUnitInterval ≃o ClosedUnitInterval) (x : ℝ) : ℝ :=
  f (Set.projIcc 0 1 zero_le_one x)

private lemma extend_coe (f : ClosedUnitInterval ≃o ClosedUnitInterval)
    (x : ClosedUnitInterval) : extend f x = (f x : ℝ) := by
  simp [extend]

private lemma extend_mem (f : ClosedUnitInterval ≃o ClosedUnitInterval) (x : ℝ) :
    extend f x ∈ Set.Icc (0 : ℝ) 1 := (f _).property

private lemma extend_mono (f : ClosedUnitInterval ≃o ClosedUnitInterval) :
    Monotone (extend f) := by
  intro x y hxy
  exact f.monotone (Set.monotone_projIcc zero_le_one hxy)

private lemma extend_one (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    extend (1 : ClosedUnitInterval ≃o ClosedUnitInterval) x = x := by
  exact congrArg Subtype.val (Set.projIcc_of_mem zero_le_one hx)

private lemma extend_mul (f k : ClosedUnitInterval ≃o ClosedUnitInterval) (x : ℝ) :
    extend (f * k) x = extend f (extend k x) := by
  simp only [extend, Set.projIcc_val]
  rfl

private lemma extend_right (f : ClosedUnitInterval ≃o ClosedUnitInterval) :
    extend f 1 = 1 := by
  change (f (Set.projIcc 0 1 zero_le_one 1) : ℝ) = 1
  have hp : Set.projIcc (0 : ℝ) 1 zero_le_one 1 = ⟨1, zero_le_one, le_rfl⟩ := by
    apply Subtype.ext
    simp
  rw [hp, orderIso_right]

private lemma positive_lower_length_bound {G : Type*} [Group G]
    (φ : G →* (ClosedUnitInterval ≃o ClosedUnitInterval))
    (hC1 : ∀ g : G, ContDiffOn ℝ 1 (extend (φ g)) (Set.Icc (0 : ℝ) 1)) (g : G) :
    ∃ c : ℝ, 0 < c ∧ ∀ x y : ClosedUnitInterval, x ≤ y →
      c * ((y : ℝ) - x) ≤ (φ g y : ℝ) - φ g x := by
  obtain ⟨K, hK⟩ := (hC1 g⁻¹).exists_lipschitzOnWith
    one_ne_zero (convex_Icc 0 1) isCompact_Icc
  have hKpos : 0 < (K : ℝ) + 1 := lt_add_of_le_of_pos K.property zero_lt_one
  refine ⟨((K : ℝ) + 1)⁻¹, inv_pos.mpr hKpos, ?_⟩
  intro x y hxy
  have hfx : 0 ≤ (φ g y : ℝ) - φ g x := sub_nonneg.mpr ((φ g).monotone hxy)
  have hx : 0 ≤ (y : ℝ) - x := sub_nonneg.mpr hxy
  have hd := hK.dist_le_mul (φ g y : ℝ) (φ g y).property
    (φ g x : ℝ) (φ g x).property
  simp only [extend_coe, φ.map_inv, RelIso.inv_apply_self, Real.dist_eq,
    abs_of_nonneg hx, abs_of_nonneg hfx] at hd
  apply (inv_mul_le_iff₀ hKpos).mpr
  calc
    (y : ℝ) - x ≤ K * ((φ g y : ℝ) - φ g x) := hd
    _ ≤ ((K : ℝ) + 1) * ((φ g y : ℝ) - φ g x) :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hfx

private noncomputable def endpointDerivative (f : ClosedUnitInterval ≃o ClosedUnitInterval) : ℝ :=
  derivWithin (extend f) (Set.Icc (0 : ℝ) 1) 1

private lemma hasDeriv_endpoint (f : ClosedUnitInterval ≃o ClosedUnitInterval)
    (hf : ContDiffOn ℝ 1 (extend f) (Set.Icc (0 : ℝ) 1)) :
    HasDerivWithinAt (extend f) (endpointDerivative f) (Set.Icc (0 : ℝ) 1) 1 :=
  (hf.differentiableOn one_ne_zero 1 ⟨zero_le_one, le_rfl⟩).hasDerivWithinAt

private lemma endpointDerivative_one :
    endpointDerivative (1 : ClosedUnitInterval ≃o ClosedUnitInterval) = 1 := by
  exact ((hasDerivWithinAt_id (1 : ℝ) (Set.Icc (0 : ℝ) 1)).congr_of_mem
    (fun x hx => extend_one x hx) ⟨zero_le_one, le_rfl⟩).derivWithin
    (uniqueDiffOn_Icc zero_lt_one 1 ⟨zero_le_one, le_rfl⟩)

private lemma endpointDerivative_mul (f k : ClosedUnitInterval ≃o ClosedUnitInterval)
    (hf : ContDiffOn ℝ 1 (extend f) (Set.Icc (0 : ℝ) 1))
    (hk : ContDiffOn ℝ 1 (extend k) (Set.Icc (0 : ℝ) 1)) :
    endpointDerivative (f * k) = endpointDerivative f * endpointDerivative k := by
  have hf' := hasDeriv_endpoint f hf
  have hf'' : HasDerivWithinAt (extend f) (endpointDerivative f)
      (Set.Icc (0 : ℝ) 1) (extend k 1) := by
    rw [extend_right k]
    exact hf'
  have hc := hf''.comp 1 (hasDeriv_endpoint k hk) (fun x _ => extend_mem k x)
  exact (hc.congr_of_mem (fun x _ => extend_mul f k x)
    ⟨zero_le_one, le_rfl⟩).derivWithin
    (uniqueDiffOn_Icc zero_lt_one 1 ⟨zero_le_one, le_rfl⟩)

private lemma endpointDerivative_nonneg (f : ClosedUnitInterval ≃o ClosedUnitInterval) :
    0 ≤ endpointDerivative f :=
  ((extend_mono f).monotoneOn (Set.Icc (0 : ℝ) 1)).derivWithin_nonneg

private lemma endpointDerivative_pos {G : Type*} [Group G]
    (φ : G →* (ClosedUnitInterval ≃o ClosedUnitInterval))
    (hC1 : ∀ g : G, ContDiffOn ℝ 1 (extend (φ g)) (Set.Icc (0 : ℝ) 1)) (g : G) :
    0 < endpointDerivative (φ g) := by
  have he := endpointDerivative_mul (φ g) (φ g⁻¹) (hC1 g) (hC1 g⁻¹)
  rw [← φ.map_mul, mul_inv_cancel, φ.map_one, endpointDerivative_one] at he
  exact lt_of_le_of_ne (endpointDerivative_nonneg _) (fun hz => by simp [← hz] at he)

private noncomputable def endpointHom {G : Type*} [Group G]
    (φ : G →* (ClosedUnitInterval ≃o ClosedUnitInterval))
    (hC1 : ∀ g : G, ContDiffOn ℝ 1 (extend (φ g)) (Set.Icc (0 : ℝ) 1)) : G →* ℝ where
  toFun g := endpointDerivative (φ g)
  map_one' := by rw [φ.map_one, endpointDerivative_one]
  map_mul' g k := by rw [φ.map_mul, endpointDerivative_mul _ _ (hC1 g) (hC1 k)]

private lemma endpointDerivative_commutator {G : Type*} [Group G]
    (φ : G →* (ClosedUnitInterval ≃o ClosedUnitInterval))
    (hC1 : ∀ g : G, ContDiffOn ℝ 1 (extend (φ g)) (Set.Icc (0 : ℝ) 1)) (g k : G) :
    endpointDerivative (φ (g * k * g⁻¹ * k⁻¹)) = 1 := by
  let d := endpointHom φ hC1
  change d (g * k * g⁻¹ * k⁻¹) = 1
  calc
    d (g * k * g⁻¹ * k⁻¹) = (d g * d g⁻¹) * (d k * d k⁻¹) := by
      simp only [map_mul]
      ring
    _ = d (g * g⁻¹) * d (k * k⁻¹) := by rw [map_mul, map_mul]
    _ = 1 := by simp

private lemma local_lower_length_bound (f : ClosedUnitInterval ≃o ClosedUnitInterval)
    (hf : ContDiffOn ℝ 1 (extend f) (Set.Icc (0 : ℝ) 1))
    (c : ℝ) (hc : c < endpointDerivative f) :
    ∃ σ : ℝ, 0 < σ ∧ σ < 1 ∧
      ∀ x y : ClosedUnitInterval, σ < (x : ℝ) → x ≤ y →
        c * ((y : ℝ) - x) ≤ (f y : ℝ) - f x := by
  have hd := hf.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
  have he := (tendsto_order.mp (hd 1 ⟨zero_le_one, le_rfl⟩)).1 c hc
  obtain ⟨U, hU, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp he
  obtain ⟨σ₀, hσ₀, hσU⟩ :=
    exists_Ioc_subset_of_mem_nhds' hU (show (0 : ℝ) < 1 from zero_lt_one)
  obtain ⟨σ, hσ, hσ₁⟩ := exists_between hσ₀.2
  refine ⟨σ, hσ₀.1.trans_lt hσ, hσ₁, ?_⟩
  intro x y hσx hxy
  rcases eq_or_lt_of_le hxy with h | h
  · subst y
    simp
  have hsubI : Set.Icc (x : ℝ) y ⊆ Set.Icc (0 : ℝ) 1 :=
    Set.Icc_subset_Icc x.property.1 y.property.2
  obtain ⟨z, hz, heq⟩ := exists_hasDerivAt_eq_slope (extend f)
    (derivWithin (extend f) (Set.Icc (0 : ℝ) 1)) h
    (hf.continuousOn.mono hsubI) (fun z hz =>
      ((hf.differentiableOn one_ne_zero z
        ⟨x.property.1.trans hz.1.le, hz.2.le.trans y.property.2⟩).hasDerivWithinAt).hasDerivAt
          (Icc_mem_nhds (x.property.1.trans_lt hz.1) (hz.2.trans_le y.property.2)))
  have hzD : c < derivWithin (extend f) (Set.Icc (0 : ℝ) 1) z :=
    hsub ⟨hσU ⟨hσ.trans (hσx.trans hz.1), hz.2.le.trans y.property.2⟩,
      x.property.1.trans hz.1.le, hz.2.le.trans y.property.2⟩
  rw [heq, extend_coe, extend_coe] at hzD
  exact ((lt_div_iff₀ (sub_pos.mpr (show (x : ℝ) < y from h))).mp hzD).le

private noncomputable def derivative (f : ClosedUnitInterval ≃o ClosedUnitInterval)
    (R : ClosedUnitInterval) : ℝ := derivWithin (extend f) (Set.Icc (0 : ℝ) 1) R

private lemma derivative_nonneg (f : ClosedUnitInterval ≃o ClosedUnitInterval) (R : ClosedUnitInterval) :
    0 ≤ derivative f R := ((extend_mono f).monotoneOn (Set.Icc (0 : ℝ) 1)).derivWithin_nonneg

private lemma hasDeriv (f : ClosedUnitInterval ≃o ClosedUnitInterval) (R : ClosedUnitInterval)
    (hf : ContDiffOn ℝ 1 (extend f) (Set.Icc (0 : ℝ) 1)) :
    HasDerivWithinAt (extend f) (derivative f R) (Set.Icc (0 : ℝ) 1) R :=
  (hf.differentiableOn one_ne_zero R R.property).hasDerivWithinAt

private lemma derivative_reciprocal (f : ClosedUnitInterval ≃o ClosedUnitInterval) (R : ClosedUnitInterval)
    (hf : ContDiffOn ℝ 1 (extend f) (Set.Icc (0 : ℝ) 1))
    (hi : ContDiffOn ℝ 1 (extend f⁻¹) (Set.Icc (0 : ℝ) 1)) (hR : f R = R) :
    derivative f R * derivative f⁻¹ R = 1 := by
  have hiR : f⁻¹ R = R := by apply f.injective; rw [RelIso.apply_inv_self, hR]
  have hd : HasDerivWithinAt (extend f) (derivative f R) (Set.Icc (0 : ℝ) 1) (extend f⁻¹ R) := by
    rw [extend_coe, hiR]
    exact hasDeriv f R hf
  have ht := hd.comp (R : ℝ) (hasDeriv f⁻¹ R hi) (fun x _ => extend_mem f⁻¹ x)
  have hId : HasDerivWithinAt (fun x : ℝ => x)
      (derivative f R * derivative f⁻¹ R) (Set.Icc (0 : ℝ) 1) R := by
    apply ht.congr_of_mem _ R.property
    intro x hx
    change x = extend f (extend f⁻¹ x)
    rw [← extend_mul, mul_inv_cancel]
    exact (extend_one x hx).symm
  have ht' := hId.derivWithin (uniqueDiffOn_Icc zero_lt_one R R.property)
  have hdId := (hasDerivWithinAt_id (R : ℝ) (Set.Icc (0 : ℝ) 1)).derivWithin
    (uniqueDiffOn_Icc zero_lt_one R R.property)
  exact ht'.symm.trans hdId

private lemma derivative_positive (f : ClosedUnitInterval ≃o ClosedUnitInterval) (R : ClosedUnitInterval)
    (hf : ContDiffOn ℝ 1 (extend f) (Set.Icc (0 : ℝ) 1))
    (hi : ContDiffOn ℝ 1 (extend f⁻¹) (Set.Icc (0 : ℝ) 1)) (hR : f R = R) :
    0 < derivative f R := by
  have ht := derivative_reciprocal f R hf hi hR
  exact lt_of_le_of_ne (derivative_nonneg f R) (fun h => by rw [← h, zero_mul] at ht; norm_num at ht)

private lemma local_lower_at (f : ClosedUnitInterval ≃o ClosedUnitInterval) (R : ClosedUnitInterval)
    (hR₀ : 0 < (R : ℝ)) (hf : ContDiffOn ℝ 1 (extend f) (Set.Icc (0 : ℝ) 1))
    (c : ℝ) (hc : c < derivative f R) :
    ∃ σ : ℝ, 0 < σ ∧ σ < (R : ℝ) ∧
      ∀ x y : ClosedUnitInterval, σ < (x : ℝ) → x ≤ y → y ≤ R →
        c * ((y : ℝ) - x) ≤ (f y : ℝ) - f x := by
  have hd := hf.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
  have he := (tendsto_order.mp (hd R R.property)).1 c hc
  obtain ⟨U, hU, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp he
  obtain ⟨σ₀, hσ₀, hσU⟩ := exists_Ioc_subset_of_mem_nhds' hU hR₀
  obtain ⟨σ, hσ, hσR⟩ := exists_between hσ₀.2
  refine ⟨σ, hσ₀.1.trans_lt hσ, hσR, ?_⟩
  intro x y hσx hxy hyR
  rcases eq_or_lt_of_le hxy with h | h
  · subst y; simp
  have hsubI : Set.Icc (x : ℝ) y ⊆ Set.Icc (0 : ℝ) 1 :=
    Set.Icc_subset_Icc x.property.1 y.property.2
  obtain ⟨z, hz, heq⟩ := exists_hasDerivAt_eq_slope (extend f)
    (derivWithin (extend f) (Set.Icc (0 : ℝ) 1)) h
    (hf.continuousOn.mono hsubI) (fun z hz =>
      ((hf.differentiableOn one_ne_zero z
        ⟨x.property.1.trans hz.1.le, hz.2.le.trans y.property.2⟩).hasDerivWithinAt).hasDerivAt
          (Icc_mem_nhds (x.property.1.trans_lt hz.1) (hz.2.trans_le y.property.2)))
  have hzD : c < derivWithin (extend f) (Set.Icc (0 : ℝ) 1) z :=
    hsub ⟨hσU ⟨hσ.trans (hσx.trans hz.1), hz.2.le.trans hyR⟩,
      x.property.1.trans hz.1.le, hz.2.le.trans y.property.2⟩
  rw [heq, extend_coe, extend_coe] at hzD
  exact ((lt_div_iff₀ (sub_pos.mpr (show (x : ℝ) < y from h))).mp hzD).le

private lemma derivative_fixed_accumulation (f : ClosedUnitInterval ≃o ClosedUnitInterval)
    (R : ClosedUnitInterval) (hf : ContDiffOn ℝ 1 (extend f) (Set.Icc (0 : ℝ) 1))
    (hR : f R = R)
    (hfix : ∀ σ : ℝ, σ < (R : ℝ) → ∃ x : ClosedUnitInterval,
      σ < (x : ℝ) ∧ (x : ℝ) < R ∧ f x = x) : derivative f R = 1 := by
  have hs := hasDerivWithinAt_iff_tendsto_slope.mp (hasDeriv f R hf)
  apply tendsto_nhds_unique_of_frequently_eq hs tendsto_const_nhds
  rw [frequently_nhdsWithin_iff, frequently_nhds_iff]
  intro U hU hUo
  obtain ⟨σ, hσ, hσU⟩ := exists_Ioc_subset_of_mem_nhds (hUo.mem_nhds hU)
    ⟨(R : ℝ) - 1, sub_lt_self _ zero_lt_one⟩
  obtain ⟨x, hσx, hxR, hfx⟩ := hfix σ hσ
  refine ⟨x, hσU ⟨hσx, hxR.le⟩, ?_, ⟨x.property, hxR.ne⟩⟩
  change slope (extend f) R x = 1
  rw [slope_def_field, extend_coe, extend_coe, hR, hfx]
  exact div_self (sub_ne_zero.mpr hxR.ne)

end IntervalAction

namespace IntervalCoordinates

private noncomputable def centered : Set.Ioo (-1 : ℝ) 1 ≃o OpenUnitInterval where
  toFun x := ⟨((x : ℝ) + 1) / 2, by constructor <;> linarith [x.property.1, x.property.2]⟩
  invFun x := ⟨2 * (x : ℝ) - 1, by constructor <;> linarith [x.property.1, x.property.2]⟩
  left_inv x := by apply Subtype.ext; dsimp; ring
  right_inv x := by apply Subtype.ext; dsimp; ring
  map_rel_iff' := by
    intro x y
    change ((x : ℝ) + 1) / 2 ≤ ((y : ℝ) + 1) / 2 ↔ (x : ℝ) ≤ y
    constructor <;> intro h <;> linarith

private noncomputable def line : OpenUnitInterval ≃o ℝ :=
  centered.symm.trans (orderIsoIooNegOneOne ℝ).symm

private def conjugate {α β : Type*} [Preorder α] [Preorder β] (e : α ≃o β) :
    (α ≃o α) →* (β ≃o β) where
  toFun := OrderIso.orderIsoCongr e e
  map_one' := by ext x; simp
  map_mul' f g := by ext x; simp

end IntervalCoordinates

namespace AffineAction

private def IsAffine (f : ℝ ≃o ℝ) : Prop :=
  ∃ a b : ℝ, 0 < a ∧ ∀ x : ℝ, f x = a * x + b

private lemma inverse_formula (f : ℝ ≃o ℝ) (a b : ℝ) (ha : a ≠ 0)
    (hf : ∀ x : ℝ, f x = a * x + b) (x : ℝ) :
    f⁻¹ x = a⁻¹ * x - a⁻¹ * b := by
  apply f.injective
  rw [RelIso.apply_inv_self, hf]
  field_simp [ha]
  ring

private lemma commutator_formula (f k : ℝ ≃o ℝ) (a b c d : ℝ)
    (ha : a ≠ 0) (hc : c ≠ 0)
    (hf : ∀ x : ℝ, f x = a * x + b) (hk : ∀ x : ℝ, k x = c * x + d) :
    ∀ x : ℝ, (f * k * f⁻¹ * k⁻¹) x = x + (a * d + b - c * b - d) := by
  intro x
  simp only [RelIso.coe_mul, Function.comp_apply, hf, hk,
    inverse_formula f a b ha hf, inverse_formula k c d hc hk]
  field_simp
  ring

private lemma dilation_pow (f : ℝ ≃o ℝ) (t : ℝ) (hf : ∀ x : ℝ, f x = t * x)
    (n : ℕ) (x : ℝ) : (f ^ n) x = t ^ n * x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', pow_succ']
    simp only [RelIso.coe_mul, Function.comp_apply, hf, ih, mul_assoc]

private def translations {G : Type*} [Group G] (ψ : G →* (ℝ ≃o ℝ)) : AddSubgroup ℝ where
  carrier := {t | ∃ g : G, ∀ x : ℝ, ψ g x = x + t}
  zero_mem' := ⟨1, fun x => by simp⟩
  add_mem' := by
    rintro s t ⟨g, hg⟩ ⟨k, hk⟩
    refine ⟨g * k, fun x => ?_⟩
    simp only [map_mul, RelIso.coe_mul, Function.comp_apply, hg, hk]
    ring
  neg_mem' := by
    rintro t ⟨g, hg⟩
    refine ⟨g⁻¹, fun x => ?_⟩
    apply (ψ g).injective
    rw [map_inv, RelIso.apply_inv_self, hg]
    ring

private lemma dense_translations {G : Type*} [Group G] (ψ : G →* (ℝ ≃o ℝ))
    (a b : G) (lam β : ℝ) (hlam : 1 < lam) (hβ : 0 < β)
    (ha : ∀ t : ℝ, ψ a t = lam * t) (hb : ∀ t : ℝ, ψ b t = t + β) :
    Dense (translations ψ : Set ℝ) := by
  apply AddSubgroup.dense_of_not_isolated_zero
  intro ε hε
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (β / ε) hlam
  have hpow : 0 < lam ^ n := pow_pos (lt_trans zero_lt_one hlam) n
  refine ⟨β / lam ^ n, ?_, div_pos hβ hpow, ?_⟩
  · refine ⟨a⁻¹ ^ n * b * a ^ n, fun x => ?_⟩
    have hinv : (ψ (a⁻¹ ^ n)) = (ψ (a ^ n))⁻¹ := by simp [map_pow]
    simp only [map_mul, RelIso.coe_mul, Function.comp_apply, hinv]
    apply (ψ (a ^ n)).injective
    rw [RelIso.apply_inv_self]
    simp only [map_pow, dilation_pow (ψ a) lam ha, hb]
    field_simp
  · exact (div_lt_iff₀ hpow).mpr (by
      have ht := (div_lt_iff₀ hε).mp hn
      rwa [mul_comm] at ht)

private lemma dense_orbits {G : Type*} [Group G] (ψ : G →* (ℝ ≃o ℝ))
    (ht : Dense (translations ψ : Set ℝ)) (x : ℝ) :
    DenseRange (fun g : G => ψ g x) := by
  apply dense_of_exists_between
  intro u v huv
  obtain ⟨t, ht', hut, htv⟩ := ht.exists_between (show u - x < v - x by linarith)
  obtain ⟨g, hg⟩ := ht'
  exact ⟨ψ g x, ⟨g, rfl⟩, by rw [hg]; linarith, by rw [hg]; linarith⟩

private lemma noncommuting_translation {G : Type*} [Group G] (ψ : G →* (ℝ ≃o ℝ))
    (hAff : ∀ g : G, IsAffine (ψ g))
    (hn : ¬ ∀ g k : G, ψ g * ψ k = ψ k * ψ g) :
    ∃ b u v : G, b = u * v * u⁻¹ * v⁻¹ ∧
      ∃ β : ℝ, 0 < β ∧ ∀ x : ℝ, ψ b x = x + β := by
  have hex : ∃ g k : G, ψ g * ψ k ≠ ψ k * ψ g := by
    by_contra h
    apply hn
    intro g k
    by_contra hne
    exact h ⟨g, k, hne⟩
  obtain ⟨g, k, hgk⟩ := hex
  obtain ⟨a, b, ha, hf⟩ := hAff g
  obtain ⟨c, d, hc, hk⟩ := hAff k
  let t := a * d + b - c * b - d
  have ht : t ≠ 0 := by
    intro ht
    apply hgk
    ext x
    simp only [RelIso.coe_mul, Function.comp_apply, hf, hk]
    dsimp [t] at ht
    nlinarith
  rcases lt_or_gt_of_ne ht with hneg | hpos
  · refine ⟨k * g * k⁻¹ * g⁻¹, k, g, rfl, -t, neg_pos.mpr hneg, ?_⟩
    intro x
    simp only [map_mul, map_inv]
    rw [commutator_formula (ψ k) (ψ g) c d a b hc.ne' ha.ne' hk hf]
    dsimp [t]
    ring
  · refine ⟨g * k * g⁻¹ * k⁻¹, g, k, rfl, t, hpos, ?_⟩
    intro x
    simp only [map_mul, map_inv]
    exact commutator_formula (ψ g) (ψ k) a b c d ha.ne' hc.ne' hf hk x

private lemma noncommuting_dilation {G : Type*} [Group G] (ψ : G →* (ℝ ≃o ℝ))
    (hAff : ∀ g : G, IsAffine (ψ g))
    (hn : ¬ ∀ g k : G, ψ g * ψ k = ψ k * ψ g) :
    ∃ a : G, ∃ c t : ℝ, 2 < c ∧ ∀ x : ℝ, ψ a x = c * (x - t) + t := by
  have hex : ∃ g : G, ∃ a b : ℝ, 0 < a ∧ a ≠ 1 ∧ ∀ x : ℝ, ψ g x = a * x + b := by
    by_contra hh
    apply hn
    intro g k
    obtain ⟨a, b, ha, hf⟩ := hAff g
    obtain ⟨c, d, hc, hk⟩ := hAff k
    have ha₁ : a = 1 := by
      by_contra hn'
      exact hh ⟨g, a, b, ha, hn', hf⟩
    have hc₁ : c = 1 := by
      by_contra hn'
      exact hh ⟨k, c, d, hc, hn', hk⟩
    ext x
    simp only [RelIso.coe_mul, Function.comp_apply, hf, hk, ha₁, hc₁, one_mul]
    ring
  obtain ⟨g, c, b, hc, hc₁, hg⟩ := hex
  have he : ∃ g : G, ∃ c b : ℝ, 1 < c ∧ ∀ x : ℝ, ψ g x = c * x + b := by
    rcases lt_or_gt_of_ne hc₁ with hlt | hgt
    · refine ⟨g⁻¹, c⁻¹, -(c⁻¹ * b), (one_lt_inv₀ hc).mpr hlt, ?_⟩
      intro x
      rw [map_inv, inverse_formula _ c b hc.ne' hg]
      rfl
    · exact ⟨g, c, b, hgt, hg⟩
  obtain ⟨g, c, b, hc, hg⟩ := he
  let t := b / (1 - c)
  have hfix : c * t + b = t := by
    dsimp [t]
    field_simp [sub_ne_zero.mpr hc.ne]
    ring
  have hgp (n : ℕ) (x : ℝ) : ψ (g ^ n) x = c ^ n * (x - t) + t := by
    induction n with
    | zero => simp
    | succ n ih =>
      simp only [pow_succ', map_mul, RelIso.coe_mul, Function.comp_apply, hg, ih]
      calc
        c * (c ^ n * (x - t) + t) + b = c * c ^ n * (x - t) + (c * t + b) := by ring
        _ = c * c ^ n * (x - t) + t := by rw [hfix]
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (2 : ℝ) hc
  exact ⟨g ^ n, c ^ n, t, hn, hgp n⟩

end AffineAction

namespace OrderCompletion

private lemma exists_below {α : Type*} [Preorder α] (i : α ↪o ℝ) (hi : DenseRange i) (x : ℝ) :
    ∃ a : α, i a < x := by
  obtain ⟨_, ⟨a, rfl⟩, _, ha⟩ := hi.exists_between (show x - 1 < x by linarith)
  exact ⟨a, ha⟩

private lemma exists_above {α : Type*} [Preorder α] (i : α ↪o ℝ) (hi : DenseRange i) (x : ℝ) :
    ∃ a : α, x < i a := by
  obtain ⟨_, ⟨a, rfl⟩, ha, _⟩ := hi.exists_between (show x < x + 1 by linarith)
  exact ⟨a, ha⟩

private noncomputable def cutMap {α : Type*} [LinearOrder α]
    (i : α ↪o ℝ) (f : α ≃o α) (x : ℝ) : ℝ :=
  sSup {y : ℝ | ∃ a : α, i a ≤ x ∧ y = i (f a)}

private lemma cut_nonempty {α : Type*} [LinearOrder α]
    (i : α ↪o ℝ) (hi : DenseRange i) (f : α ≃o α) (x : ℝ) :
    {y : ℝ | ∃ a : α, i a ≤ x ∧ y = i (f a)}.Nonempty := by
  obtain ⟨a, ha⟩ := exists_below i hi x
  exact ⟨i (f a), a, ha.le, rfl⟩

private lemma cut_bdd {α : Type*} [LinearOrder α]
    (i : α ↪o ℝ) (hi : DenseRange i) (f : α ≃o α) (x : ℝ) :
    BddAbove {y : ℝ | ∃ a : α, i a ≤ x ∧ y = i (f a)} := by
  obtain ⟨a, ha⟩ := exists_above i hi x
  refine ⟨i (f a), ?_⟩
  rintro y ⟨b, hb, rfl⟩
  exact i.monotone (f.monotone (i.le_iff_le.mp (hb.trans ha.le)))

private lemma cut_eq {α : Type*} [LinearOrder α]
    (i : α ↪o ℝ) (hi : DenseRange i) (f : α ≃o α) (a : α) :
    cutMap i f (i a) = i (f a) := by
  apply le_antisymm
  · exact csSup_le (cut_nonempty i hi f (i a)) (by
      rintro y ⟨b, hb, rfl⟩
      exact i.monotone (f.monotone (i.le_iff_le.mp hb)))
  · exact le_csSup (cut_bdd i hi f (i a)) ⟨a, le_rfl, rfl⟩

private lemma cut_mono {α : Type*} [LinearOrder α]
    (i : α ↪o ℝ) (hi : DenseRange i) (f : α ≃o α) : Monotone (cutMap i f) := by
  intro x y hxy
  exact csSup_le_csSup (cut_bdd i hi f y) (cut_nonempty i hi f x)
    (by rintro z ⟨a, ha, rfl⟩; exact ⟨a, ha.trans hxy, rfl⟩)

private lemma cut_strictMono {α : Type*} [LinearOrder α]
    (i : α ↪o ℝ) (hi : DenseRange i) (f : α ≃o α) : StrictMono (cutMap i f) := by
  intro x y hxy
  obtain ⟨_, ⟨a, rfl⟩, hxa, hay⟩ := hi.exists_between hxy
  obtain ⟨_, ⟨b, rfl⟩, hab, hby⟩ := hi.exists_between hay
  have h₁ := cut_mono i hi f hxa.le
  have h₂ := cut_mono i hi f hby.le
  rw [cut_eq i hi] at h₁
  rw [cut_eq i hi] at h₂
  exact h₁.trans_lt ((i.strictMono (f.strictMono (i.lt_iff_lt.mp hab))).trans_le h₂)

private lemma cut_dense {α : Type*} [LinearOrder α]
    (i : α ↪o ℝ) (hi : DenseRange i) (f : α ≃o α) : DenseRange (cutMap i f) := by
  apply hi.mono
  rintro y ⟨a, rfl⟩
  exact ⟨i (f.symm a), by rw [cut_eq i hi, f.apply_symm_apply]⟩

private lemma cut_surjective {α : Type*} [LinearOrder α]
    (i : α ↪o ℝ) (hi : DenseRange i) (f : α ≃o α) : Function.Surjective (cutMap i f) := by
  have hd := cut_dense i hi f
  have hc := (cut_mono i hi f).continuous_of_denseRange hd
  intro t
  obtain ⟨_, ⟨x, rfl⟩, _, hx⟩ := hd.exists_between (show t - 1 < t by linarith)
  obtain ⟨_, ⟨y, rfl⟩, hy, _⟩ := hd.exists_between (show t < t + 1 by linarith)
  exact intermediate_value_univ x y hc ⟨hx.le, hy.le⟩

private noncomputable def liftIso {α : Type*} [LinearOrder α]
    (i : α ↪o ℝ) (hi : DenseRange i) (f : α ≃o α) : ℝ ≃o ℝ :=
  (cut_strictMono i hi f).orderIsoOfSurjective (cutMap i f) (cut_surjective i hi f)

private lemma liftIso_eq {α : Type*} [LinearOrder α]
    (i : α ↪o ℝ) (hi : DenseRange i) (f : α ≃o α) (a : α) :
    liftIso i hi f (i a) = i (f a) := cut_eq i hi f a

private noncomputable def realize {α : Type*} [LinearOrder α]
    (i : α ↪o ℝ) (hi : DenseRange i) : (α ≃o α) →* (ℝ ≃o ℝ) where
  toFun := liftIso i hi
  map_one' := by
    apply DFunLike.ext'
    apply hi.equalizer (liftIso i hi 1).continuous continuous_id
    funext a
    exact liftIso_eq i hi 1 a
  map_mul' f k := by
    apply DFunLike.ext'
    apply hi.equalizer (liftIso i hi (f * k)).continuous
      ((liftIso i hi f).continuous.comp (liftIso i hi k).continuous)
    funext a
    simp only [Function.comp_apply, RelIso.coe_mul, liftIso_eq]

private def restrict {G : Type*} [Group G] (φ : G →* (ℝ ≃o ℝ))
    (s : Set ℝ) (hs : ∀ (g : G) (x : ℝ), x ∈ s → φ g x ∈ s) :
    G →* (s ≃o s) where
  toFun g :=
    { toFun x := ⟨φ g x, hs g x x.property⟩
      invFun x := ⟨φ g⁻¹ x, hs g⁻¹ x x.property⟩
      left_inv x := by apply Subtype.ext; simp
      right_inv x := by apply Subtype.ext; simp
      map_rel_iff' := by intro x y; exact (φ g).le_iff_le }
  map_one' := by ext x; exact congrArg (fun f : ℝ ≃o ℝ => f x) φ.map_one
  map_mul' g k := by ext x; exact congrArg (fun f : ℝ ≃o ℝ => f x) (φ.map_mul g k)

end OrderCompletion

namespace SolvableAlgebra

private lemma virtually_solvable_image {G H : Type*} [Group G] [Group H]
    (hvirt : ∃ N : Subgroup G, N.Normal ∧ N.FiniteIndex ∧ Group.IsSolvable N)
    (f : G →* H) (hf : Function.Surjective f) :
    ∃ N : Subgroup H, N.Normal ∧ N.FiniteIndex ∧ Group.IsSolvable N := by
  obtain ⟨N, hNn, hNf, hNs⟩ := hvirt
  let : N.Normal := hNn
  let : N.FiniteIndex := hNf
  let : Group.IsSolvable N := hNs
  let K := N.map f
  have hKnormal : K.Normal := Subgroup.Normal.map hNn f hf
  have hKfinite : K.FiniteIndex := Subgroup.FiniteIndex.map_of_surjective N hf
  let h : N →* K :=
    { toFun x := ⟨f x, Subgroup.mem_map_of_mem f x.property⟩
      map_one' := by apply Subtype.ext; exact f.map_one
      map_mul' a b := by apply Subtype.ext; exact f.map_mul a b }
  have hh : Function.Surjective h := by
    intro y
    obtain ⟨x, hx, hxy⟩ := y.property
    exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
  exact ⟨K, hKnormal, hKfinite, Group.isSolvable_of_surjective hh⟩

private lemma abelian_normal_exists (G : Type*) [Group G]
    (hvirt : ∃ N : Subgroup G, N.Normal ∧ N.FiniteIndex ∧ Group.IsSolvable N)
    (φ : G →* (ℝ ≃o ℝ)) (hfaith : Function.Injective φ) (hntriv : ∃ g : G, g ≠ 1) :
    ∃ A : Subgroup G, A.Normal ∧ (∃ a : A, a ≠ 1) ∧
      (∀ a b : A, a * b = b * a) := by
  obtain ⟨N, hNnorm, hNfin, hNsol⟩ := hvirt
  let : N.Normal := hNnorm
  let : N.FiniteIndex := hNfin
  let : Group.IsSolvable N := hNsol
  have hNbot : N ≠ ⊥ := by
    intro hNb
    obtain ⟨g, hg⟩ := hntriv
    obtain ⟨n, hn, _, hgn⟩ := N.exists_pow_mem_of_index_ne_zero
      (Subgroup.FiniteIndex.index_ne_zero (H := N)) g
    have hgn' : g ^ n = 1 := by simpa [hNb] using hgn
    have hall : ∀ x : ℝ, φ g x = x := by
      intro x
      have hp : (φ g ^ n) x = x := by rw [← map_pow, hgn', map_one]; rfl
      have hpos : ∀ m : ℕ, x < φ g x → x < (φ g ^ (m + 1)) x := by
        intro m hx
        induction m with
        | zero => simpa using hx
        | succ m ih => rw [pow_succ']; exact hx.trans ((φ g).strictMono ih)
      have hneg : ∀ m : ℕ, φ g x < x → (φ g ^ (m + 1)) x < x := by
        intro m hx
        induction m with
        | zero => simpa using hx
        | succ m ih => rw [pow_succ']; exact ((φ g).strictMono ih).trans hx
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      rcases lt_trichotomy (φ g x) x with h | h | h
      · exact False.elim ((hneg m h).ne hp)
      · exact h
      · exact False.elim ((hpos m h).ne hp.symm)
    apply hg
    apply hfaith
    ext x
    simpa using hall x
  have hd0 : Subgroup.derivedSeries N 0 ≠ ⊥ := by
    rw [Subgroup.derivedSeries_zero]
    intro ht
    apply hNbot
    apply le_antisymm _ bot_le
    intro n hn
    have hmem : (⟨n, hn⟩ : N) ∈ (⊤ : Subgroup N) := Subgroup.mem_top _
    rw [ht, Subgroup.mem_bot] at hmem
    exact congrArg Subtype.val hmem
  obtain ⟨m, hm⟩ := (Group.isSolvable_def N).mp hNsol
  have hex : ∃ n : ℕ, Subgroup.derivedSeries N n ≠ ⊥ ∧ Subgroup.derivedSeries N (n + 1) = ⊥ := by
    have hh : ∀ m : ℕ, Subgroup.derivedSeries N m = ⊥ →
        ∃ n : ℕ, Subgroup.derivedSeries N n ≠ ⊥ ∧ Subgroup.derivedSeries N (n + 1) = ⊥ := by
      intro m
      induction m with
      | zero => intro h; exact False.elim (hd0 h)
      | succ m ih =>
        intro hm
        by_cases hb : Subgroup.derivedSeries N m = ⊥
        · exact ih hb
        · exact ⟨m, hb, hm⟩
    exact hh m hm
  obtain ⟨n, hn, hnext⟩ := hex
  let B := Subgroup.derivedSeries N n
  let A := B.map N.subtype
  have hAbot : A ≠ ⊥ := by
    intro hA
    apply hn
    apply le_antisymm _ bot_le
    intro b hb
    have ha : (b : G) ∈ A := Subgroup.mem_map_of_mem _ hb
    rw [hA, Subgroup.mem_bot] at ha
    exact Subtype.ext ha
  have hBcomm : ∀ a b : B, a * b = b * a := by
    intro a b
    apply Subtype.ext
    have hc := Subgroup.commutator_mem_commutator a.property b.property
    change (a : N) * (b : N) * (a : N)⁻¹ * (b : N)⁻¹ ∈ Subgroup.derivedSeries N (n + 1) at hc
    rw [hnext, Subgroup.mem_bot] at hc
    exact commutatorElement_eq_one_iff_mul_comm.mp hc
  refine ⟨A, inferInstance, ?_, ?_⟩
  · have hex : ∃ a ∈ A, a ≠ (1 : G) := by
      by_contra h
      apply hAbot
      apply le_antisymm _ bot_le
      intro a ha
      by_contra hne
      exact h ⟨a, ha, hne⟩
    obtain ⟨a, ha, hne⟩ := hex
    exact ⟨⟨a, ha⟩, fun h => hne (congrArg Subtype.val h)⟩
  · intro a b
    obtain ⟨u, hu, hUa⟩ := a.property
    obtain ⟨v, hv, hVb⟩ := b.property
    have ht := congrArg (fun x : B => ((x : N) : G)) (hBcomm ⟨u, hu⟩ ⟨v, hv⟩)
    apply Subtype.ext
    change (u : G) = (a : G) at hUa
    change (v : G) = (b : G) at hVb
    change (u : G) * v = (v : G) * u at ht
    change (a : G) * b = (b : G) * a
    simpa only [hUa, hVb] using ht

end SolvableAlgebra

namespace SolvableTranslationNumber

private lemma real_eq_zero_of_nat_mul_bounded (x C : ℝ) (h : ∀ n : ℕ, |(n : ℝ) * x| ≤ C) : x = 0 := by
  by_contra hx
  have ha : 0 < |x| := abs_pos.mpr hx
  obtain ⟨n, hn⟩ := exists_nat_gt (C / |x|)
  have hn' : C < (n : ℝ) * |x| := (div_lt_iff₀ ha).mp hn
  have hh := h n
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg n)] at hh
  exact hn'.not_ge hh

private lemma quasi_mul_normal {G : Type*} [Group G] (T : G → ℝ) (C : ℝ)
    (hp : ∀ (g : G) (n : ℕ), T (g ^ n) = n * T g)
    (hq : ∀ g h : G, |T (g * h) - T g - T h| ≤ C)
    (N : Subgroup G) [N.Normal] (hz : ∀ n ∈ N, T n = 0)
    (g n : G) (hn : n ∈ N) : T (g * n) = T g := by
  have hex : ∀ k : ℕ, ∃ n' ∈ N, (g * n) ^ k = g ^ k * n' := by
    intro k
    induction k with
    | zero => exact ⟨1, N.one_mem, by simp⟩
    | succ k ih =>
      obtain ⟨m, hm, hpow⟩ := ih
      refine ⟨g⁻¹ * m * g * n, N.mul_mem ?_ hn, ?_⟩
      · simpa using (inferInstance : N.Normal).conj_mem m hm g⁻¹
      · rw [pow_succ, pow_succ, hpow]
        simp only [mul_assoc, mul_inv_cancel_left]
  have hh : T (g * n) - T g = 0 := by
    apply real_eq_zero_of_nat_mul_bounded _ C
    intro k
    obtain ⟨m, hm, heq⟩ := hex k
    have ht := hq (g ^ k) m
    rw [← heq, hp, hp, hz m hm, sub_zero] at ht
    simpa only [mul_sub] using ht
  exact sub_eq_zero.mp hh

private lemma quasi_commutator_bound {G : Type*} [Group G] (T : G → ℝ) (C : ℝ)
    (hi : ∀ g : G, T g⁻¹ = -T g)
    (hc : ∀ g h : G, T (g * h * g⁻¹) = T h)
    (hq : ∀ g h : G, |T (g * h) - T g - T h| ≤ C)
    (g h : G) : |T (g * h * g⁻¹ * h⁻¹)| ≤ C := by
  have ht := hq (g * h * g⁻¹) h⁻¹
  simpa [hc, hi] using ht

private lemma commutator_vanishes {G : Type*} [Group G] (T : G → ℝ) (C : ℝ)
    (h₁ : T 1 = 0) (hi : ∀ g : G, T g⁻¹ = -T g)
    (hc : ∀ g h : G, T (g * h * g⁻¹) = T h)
    (hq : ∀ g h : G, |T (g * h) - T g - T h| ≤ C)
    (hadd : ∀ g ∈ commutator G, ∀ h ∈ commutator G, T (g * h) = T g + T h)
    (g h : G) : T (g * h * g⁻¹ * h⁻¹) = 0 := by
  have hm (g h : G) : g * h * g⁻¹ * h⁻¹ ∈ commutator G :=
    Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  have he : ∀ n : ℕ, T (g * h ^ n * g⁻¹ * (h ^ n)⁻¹) = n * T (g * h * g⁻¹ * h⁻¹) := by
    intro n
    induction n with
    | zero => simp [h₁]
    | succ n ih =>
      have hmul : g * h ^ (n + 1) * g⁻¹ * (h ^ (n + 1))⁻¹ =
          (g * h * g⁻¹ * h⁻¹) * (h * (g * h ^ n * g⁻¹ * (h ^ n)⁻¹) * h⁻¹) := by
        simp [pow_succ', mul_assoc]
      rw [hmul, hadd _ (hm g h) _ ((inferInstance : (commutator G).Normal).conj_mem _ (hm g (h ^ n)) h),
        hc, ih, Nat.cast_add, Nat.cast_one]
      ring
  apply real_eq_zero_of_nat_mul_bounded _ C
  intro n
  rw [← he]
  exact quasi_commutator_bound T C hi hc hq g (h ^ n)

private lemma derived_commutator (G : Type*) [Group G] (n : ℕ) :
    (Subgroup.derivedSeries (commutator G) n).map (commutator G).subtype = Subgroup.derivedSeries G (n + 1) := by
  induction n with
  | zero =>
    rw [Subgroup.derivedSeries_zero, Subgroup.derivedSeries_one, Subgroup.map_top, Subgroup.range_subtype]
  | succ n ih =>
    rw [Subgroup.derivedSeries_succ, Subgroup.map_commutator, ih]
    rfl

private lemma homogeneous_quasi_additive (n : ℕ) :
    ∀ (G : Type*) [Group G] (_hsol : Subgroup.derivedSeries G n = ⊥) (T : G → ℝ) (C : ℝ),
      T 1 = 0 → (∀ g : G, T g⁻¹ = -T g) →
      (∀ (g : G) (k : ℕ), T (g ^ k) = k * T g) →
      (∀ g h : G, T (g * h * g⁻¹) = T h) →
      (∀ g h : G, |T (g * h) - T g - T h| ≤ C) →
      ∀ g h : G, T (g * h) = T g + T h := by
  induction n with
  | zero =>
    intro G _ hsol T C h₁ hi hp hc hq g h
    have htop : (⊤ : Subgroup G) = ⊥ := hsol
    have hg : g = 1 := by
      have ht : g ∈ (⊤ : Subgroup G) := Subgroup.mem_top _
      simpa [htop] using ht
    simp [hg, h₁]
  | succ n ih =>
    intro G _ hsol T C h₁ hi hp hc hq
    have hsol' : Subgroup.derivedSeries (commutator G) n = ⊥ := by
      have ht := derived_commutator G n
      rw [hsol] at ht
      exact ((Subgroup.derivedSeries (commutator G) n).map_eq_bot_iff_of_injective
        (commutator G).subtype_injective).mp ht
    have hadd' : ∀ a b : commutator G, T (a * b) = T a + T b :=
      ih (commutator G) hsol' (fun a => T a) C h₁ (fun g => hi g)
        (fun g k => hp g k) (fun g h => hc g h) (fun g h => hq g h)
    have hadd : ∀ g ∈ commutator G, ∀ h ∈ commutator G, T (g * h) = T g + T h :=
      fun g hg h hh => hadd' ⟨g, hg⟩ ⟨h, hh⟩
    let τ : commutator G →* Multiplicative ℝ :=
      { toFun a := Multiplicative.ofAdd (T a)
        map_one' := h₁
        map_mul' := hadd' }
    have hz : ∀ g ∈ commutator G, T g = 0 := by
      intro g hg
      rw [commutator_eq_closure] at hg
      induction hg using Subgroup.closure_induction with
      | mem g hg =>
        obtain ⟨a, b, rfl⟩ := hg
        exact commutator_vanishes T C h₁ hi hc hq hadd a b
      | one => exact h₁
      | mul a b ha hb haT hbT =>
        have ha' : a ∈ commutator G := by rwa [commutator_eq_closure]
        have hb' : b ∈ commutator G := by rwa [commutator_eq_closure]
        rw [hadd a ha' b hb', haT, hbT, add_zero]
      | inv a ha haT => rw [hi, haT, neg_zero]
    intro g h
    have hquot (k : ℕ) : ∃ z ∈ commutator G, (g * h) ^ k = (g ^ k * h ^ k) * z := by
      let q := QuotientGroup.mk' (commutator G)
      have he : q ((g ^ k * h ^ k)⁻¹ * (g * h) ^ k) = 1 := by
        rw [map_mul, map_inv, map_pow, map_mul, map_mul, map_pow, map_pow]
        have hcgh : Commute (q g) (q h) := mul_comm' _ _
        rw [hcgh.mul_pow, inv_mul_cancel]
      have hz' : (g ^ k * h ^ k)⁻¹ * (g * h) ^ k ∈ commutator G :=
        (QuotientGroup.eq_one_iff _).mp he
      exact ⟨_, hz', by simp only [mul_inv_cancel_left]⟩
    have ht : T (g * h) - T g - T h = 0 := by
      apply real_eq_zero_of_nat_mul_bounded _ C
      intro k
      obtain ⟨z, hz', hpow⟩ := hquot k
      have he : T ((g * h) ^ k) = T (g ^ k * h ^ k) := by
        rw [hpow]
        exact quasi_mul_normal T C hp hq (commutator G) hz _ z hz'
      have hb := hq (g ^ k) (h ^ k)
      rw [← he, hp, hp, hp] at hb
      simpa only [mul_sub] using hb
    linarith

private lemma transnum_quasi (f g : CircleDeg1Lift) :
    |(f * g).translationNumber - f.translationNumber - g.translationNumber| ≤ 4 := by
  have h₁ := (f * g).dist_map_zero_translationNumber_le
  have h₂ := f.dist_map_zero_translationNumber_le
  have h₃ := g.dist_map_zero_translationNumber_le
  have h₄ := f.dist_map_map_zero_lt g
  rw [Real.dist_eq, abs_le] at h₁ h₂ h₃
  rw [Real.dist_eq, abs_lt] at h₄
  change |(f * g).translationNumber - f.translationNumber - g.translationNumber| ≤ 4
  have hm : (f * g) 0 = f (g 0) := rfl
  rw [hm] at h₁
  rw [abs_le]
  constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2, h₃.1, h₃.2, h₄.1, h₄.2]

private lemma solvable_transnum_additive {G : Type*} [Group G] [Group.IsSolvable G]
    (φ : G →* CircleDeg1Liftˣ) (g h : G) :
    (φ (g * h) : CircleDeg1Lift).translationNumber =
      (φ g : CircleDeg1Lift).translationNumber + (φ h : CircleDeg1Lift).translationNumber := by
  obtain ⟨n, hn⟩ := (Group.isSolvable_def G).mp (inferInstance : Group.IsSolvable G)
  apply homogeneous_quasi_additive n G hn (fun g => (φ g : CircleDeg1Lift).translationNumber) 4
  · simp
  · intro g; simp
  · intro g k; simp
  · intro g h; simp [map_mul, map_inv]
  · intro g h; simpa only [map_mul, Units.val_mul] using transnum_quasi (φ g) (φ h)

private noncomputable def transnumHom {G : Type*} [Group G] [Group.IsSolvable G]
    (φ : G →* CircleDeg1Liftˣ) : G →* Multiplicative ℝ where
  toFun g := Multiplicative.ofAdd (φ g : CircleDeg1Lift).translationNumber
  map_one' := by simp
  map_mul' := solvable_transnum_additive φ

private lemma virtual_transnum_additive {G : Type*} [Group G]
    (N : Subgroup G) [N.FiniteIndex] [Group.IsSolvable N]
    (φ : G →* CircleDeg1Liftˣ) :
    ∀ g h : G, (φ (g * h) : CircleDeg1Lift).translationNumber =
      (φ g : CircleDeg1Lift).translationNumber + (φ h : CircleDeg1Lift).translationNumber := by
  let τ := transnumHom (φ.comp N.subtype)
  let T := MonoidHom.transfer τ
  have hT (g : G) : (T g).toAdd = N.index * (φ g : CircleDeg1Lift).translationNumber := by
    classical
    let : Finite (G ⧸ N) := N.finite_quotient_of_finiteIndex
    let : Fintype (Quotient (MulAction.orbitRel (Subgroup.zpowers g) (G ⧸ N))) := Fintype.ofFinite _
    rw [show T g = MonoidHom.transfer τ g from rfl,
      MonoidHom.transfer_eq_prod_quotient_orbitRel_zpowers_quot]
    change (∑ q : Quotient (MulAction.orbitRel (Subgroup.zpowers g) (G ⧸ N)),
      (τ ⟨q.out.out⁻¹ * g ^ Function.minimalPeriod (g • ·) q.out * q.out.out,
        QuotientGroup.out_conj_pow_minimalPeriod_mem N g q.out⟩).toAdd) = _
    have he (q : Quotient (MulAction.orbitRel (Subgroup.zpowers g) (G ⧸ N))) :
        (τ ⟨q.out.out⁻¹ * g ^ Function.minimalPeriod (g • ·) q.out * q.out.out,
          QuotientGroup.out_conj_pow_minimalPeriod_mem N g q.out⟩).toAdd =
          (Function.minimalPeriod (g • ·) q.out : ℝ) * (φ g : CircleDeg1Lift).translationNumber := by
      change (φ (q.out.out⁻¹ * g ^ Function.minimalPeriod (g • ·) q.out * q.out.out) :
        CircleDeg1Lift).translationNumber = _
      simp only [map_mul, map_inv, map_pow, Units.val_mul]
      rw [CircleDeg1Lift.translationNumber_conj_eq']
      change ((φ g : CircleDeg1Lift) ^ Function.minimalPeriod (g • ·) q.out).translationNumber = _
      rw [CircleDeg1Lift.translationNumber_pow]
    simp_rw [he]
    rw [← Finset.sum_mul, ← Nat.cast_sum]
    congr 1
    exact congrArg (fun n : ℕ => (n : ℝ)) (Subgroup.index_eq_sum_minimalPeriod N g).symm
  intro g h
  have ht := congrArg Multiplicative.toAdd (T.map_mul g h)
  change (T (g * h)).toAdd = (T g).toAdd + (T h).toAdd at ht
  rw [hT, hT, hT, ← mul_add] at ht
  have hn : (N.index : ℝ) ≠ 0 := by exact_mod_cast (Subgroup.FiniteIndex.index_ne_zero (H := N))
  exact mul_left_cancel₀ hn ht

private lemma virtual_circle_semiconjugacy {G : Type*} [Group G]
    (hvirt : ∃ N : Subgroup G, N.Normal ∧ N.FiniteIndex ∧ Group.IsSolvable N)
    (φ : G →* CircleDeg1Liftˣ) :
    ∃ h : CircleDeg1Lift, ∀ g : G, ∀ x : ℝ,
      h (φ g x) = h x + (φ g : CircleDeg1Lift).translationNumber := by
  obtain ⟨N, _, hNfin, hNsol⟩ := hvirt
  let : N.FiniteIndex := hNfin
  let : Group.IsSolvable N := hNsol
  let τ : G →* Multiplicative ℝ :=
    { toFun g := Multiplicative.ofAdd (φ g : CircleDeg1Lift).translationNumber
      map_one' := by simp
      map_mul' := virtual_transnum_additive N φ }
  let φ₀ := (Units.coeHom CircleDeg1Lift).comp φ
  let ψ := (Units.coeHom CircleDeg1Lift).comp (CircleDeg1Lift.translate.comp τ)
  have he : ∀ g : G, (φ₀ g).translationNumber = (ψ g).translationNumber := by
    intro g
    exact (CircleDeg1Lift.translationNumber_translate _).symm
  obtain ⟨h, hh⟩ := CircleDeg1Lift.semiconj_of_group_action_of_forall_translationNumber_eq φ₀ ψ he
  refine ⟨h, fun g x => ?_⟩
  have ht := hh g x
  change h (φ g x) = (φ g : CircleDeg1Lift).translationNumber + h x at ht
  exact ht.trans (add_comm _ _)

end SolvableTranslationNumber

namespace LineAction

private lemma free_sign_uniform {A : Type*} [Group A] (φ : A →* (ℝ ≃o ℝ))
    (hfree : ∀ a : A, (∃ x : ℝ, φ a x = x) → a = 1)
    (a : A) (p : ℝ) (hp : p < φ a p) : ∀ x : ℝ, x < φ a x := by
  intro x
  by_contra hn
  have hle : φ a x ≤ x := le_of_not_gt hn
  have hc : Continuous (fun y : ℝ => φ a y - y) := (φ a).continuous.sub continuous_id
  obtain ⟨y, hy⟩ := intermediate_value_univ x p hc
    (show (0 : ℝ) ∈ Set.Icc (φ a x - x) (φ a p - p) from
      ⟨sub_nonpos.mpr hle, (sub_pos.mpr hp).le⟩)
  have ha := hfree a ⟨y, sub_eq_zero.mp hy⟩
  rw [ha, map_one, RelIso.one_apply] at hp
  exact hp.false

private lemma free_compare {A : Type*} [Group A] (φ : A →* (ℝ ≃o ℝ))
    (hfree : ∀ a : A, (∃ x : ℝ, φ a x = x) → a = 1)
    (a b : A) (p x : ℝ) (h : φ a p ≤ φ b p) : φ a x ≤ φ b x := by
  rcases eq_or_lt_of_le h with he | hl
  · have hab : a⁻¹ * b = 1 := by
      apply hfree
      refine ⟨p, ?_⟩
      rw [map_mul, map_inv]
      change (φ a)⁻¹ (φ b p) = p
      rw [← he, RelIso.inv_apply_self]
    have ha : b = a := by
      have ht := congrArg (a * ·) hab
      simpa [mul_assoc] using ht
    rw [ha]
  · have hp : p < φ (a⁻¹ * b) p := by
      rw [map_mul, map_inv]
      have ht := (φ a)⁻¹.strictMono hl
      simpa using ht
    have hx := free_sign_uniform φ hfree (a⁻¹ * b) p hp x
    have ht := (φ a).strictMono hx
    simpa using ht.le

private lemma free_evaluation_injective {A : Type*} [Group A] (φ : A →* (ℝ ≃o ℝ))
    (hfree : ∀ a : A, (∃ x : ℝ, φ a x = x) → a = 1) (p : ℝ) :
    Function.Injective (fun a : A => φ a p) := by
  intro a b hab
  change φ a p = φ b p at hab
  have h : a⁻¹ * b = 1 := by
    apply hfree
    refine ⟨p, ?_⟩
    rw [map_mul, map_inv]
    change (φ a)⁻¹ (φ b p) = p
    rw [← hab, RelIso.inv_apply_self]
  exact inv_mul_eq_one.mp h

private lemma pow_cofinal (f : ℝ ≃o ℝ) (hf : ∀ x : ℝ, x < f x) (x y : ℝ) :
    ∃ n : ℕ, y < (f ^ n) x := by
  by_contra hn
  let S := Set.range (fun n : ℕ => (f ^ n) x)
  have hSn : S.Nonempty := Set.range_nonempty _
  have hSb : BddAbove S := ⟨y, by
    rintro z ⟨n, rfl⟩
    exact le_of_not_gt (fun h => hn ⟨n, h⟩)⟩
  have hlub := f.isLUB_image'.mpr (isLUB_csSup hSn hSb)
  have hbound : sSup S ∈ upperBounds (f '' S) := by
    rintro z ⟨w, ⟨n, rfl⟩, rfl⟩
    apply le_csSup hSb
    refine ⟨n + 1, ?_⟩
    change (f ^ (n + 1)) x = f ((f ^ n) x)
    rw [pow_succ']
    rfl
  exact (hf (sSup S)).not_ge (hlub.2 hbound)

private lemma free_abelian_translation_coordinate {A : Type*} [CommGroup A]
    (φ : A →* (ℝ ≃o ℝ)) (hfree : ∀ a : A, (∃ x : ℝ, φ a x = x) → a = 1) :
    ∃ τ : A →* Multiplicative ℝ, Function.Injective τ ∧
      ∀ a b : A, Multiplicative.toAdd (τ a) ≤ Multiplicative.toAdd (τ b) ↔
        φ a 0 ≤ φ b 0 := by
  let O := Additive A
  let j : O → ℝ := fun a => φ a.toMul 0
  have hj : Function.Injective j := free_evaluation_injective φ hfree 0
  let : LinearOrder O := LinearOrder.lift' j hj
  let : IsOrderedAddMonoid O :=
    { add_le_add_left := fun a b hab c => by
        change φ (a.toMul * c.toMul) 0 ≤ φ (b.toMul * c.toMul) 0
        rw [map_mul, map_mul]
        exact free_compare φ hfree _ _ 0 (φ c.toMul 0) hab }
  let : Archimedean O :=
    ⟨fun a b hb => by
      have hb₀ : 0 < φ b.toMul 0 := by
        change φ 1 0 < φ b.toMul 0 at hb
        simpa using hb
      obtain ⟨n, hn⟩ := pow_cofinal (φ b.toMul) (free_sign_uniform φ hfree _ _ hb₀) 0 (φ a.toMul 0)
      refine ⟨n, ?_⟩
      change φ a.toMul 0 ≤ φ (b.toMul ^ n) 0
      rw [map_pow]
      exact hn.le⟩
  obtain ⟨τ, hτ⟩ := Archimedean.exists_orderAddMonoidHom_real_injective O
  refine ⟨τ.toAddMonoidHom.toMultiplicative, hτ, fun a b => ?_⟩
  exact ((OrderHomClass.mono τ).strictMono_of_injective hτ).le_iff_le

private lemma countable_group (G : Type*) [Group G] [Group.FG G] : Countable G := by
  obtain ⟨S, hS, f, hf⟩ := Group.fg_iff_exists_freeGroup_hom_surjective.mp
    (inferInstance : Group.FG G)
  let : Countable S := hS.countable.to_subtype
  exact Function.Surjective.countable hf

private lemma fixed_sSup {G : Type*} [Group G] (φ : G →* (ℝ ≃o ℝ))
    {s : Set ℝ} (hne : s.Nonempty) (hbdd : BddAbove s)
    (hinv : ∀ (g : G) (x : ℝ), x ∈ s → φ g x ∈ s) :
    ∀ g : G, φ g (sSup s) = sSup s := by
  have hle (g : G) : sSup s ≤ φ g (sSup s) := by
    apply csSup_le hne
    intro x hx
    have h := (φ g).monotone (le_csSup hbdd (hinv g⁻¹ x hx))
    rw [φ.map_inv, RelIso.apply_inv_self] at h
    exact h
  intro g
  apply le_antisymm
  · have h := (φ g).monotone (hle g⁻¹)
    rw [φ.map_inv, RelIso.apply_inv_self] at h
    exact h
  · exact hle g

private lemma fixed_sInf {G : Type*} [Group G] (φ : G →* (ℝ ≃o ℝ))
    {s : Set ℝ} (hne : s.Nonempty) (hbdd : BddBelow s)
    (hinv : ∀ (g : G) (x : ℝ), x ∈ s → φ g x ∈ s) :
    ∀ g : G, φ g (sInf s) = sInf s := by
  have hle (g : G) : φ g (sInf s) ≤ sInf s := by
    apply le_csInf hne
    intro x hx
    have h := (φ g).monotone (csInf_le hbdd (hinv g⁻¹ x hx))
    rw [φ.map_inv, RelIso.apply_inv_self] at h
    exact h
  intro g
  apply le_antisymm
  · exact hle g
  · have h := (φ g).monotone (hle g⁻¹)
    rw [φ.map_inv, RelIso.apply_inv_self] at h
    exact h

private lemma orbit_invariant {G : Type*} [Group G] (φ : G →* (ℝ ≃o ℝ))
    (x : ℝ) (g : G) (y : ℝ) (hy : y ∈ Set.range (fun k : G => φ k x)) :
    φ g y ∈ Set.range (fun k : G => φ k x) := by
  obtain ⟨k, rfl⟩ := hy
  refine ⟨g * k, ?_⟩
  change φ (g * k) x = φ g (φ k x)
  rw [φ.map_mul]
  rfl

private lemma orbit_cofinal {G : Type*} [Group G] (φ : G →* (ℝ ≃o ℝ))
    (hirr : ∀ x : ℝ, ∃ g : G, φ g x ≠ x) (x y : ℝ) :
    ∃ g : G, y < φ g x := by
  by_contra hn
  have hbdd : BddAbove (Set.range (fun g : G => φ g x)) := by
    refine ⟨y, ?_⟩
    rintro z ⟨g, rfl⟩
    exact le_of_not_gt (fun h => hn ⟨g, h⟩)
  obtain ⟨g, hg⟩ := hirr (sSup (Set.range (fun g : G => φ g x)))
  exact hg (fixed_sSup φ (Set.range_nonempty _) hbdd (orbit_invariant φ x) g)

private lemma orbit_coinitial {G : Type*} [Group G] (φ : G →* (ℝ ≃o ℝ))
    (hirr : ∀ x : ℝ, ∃ g : G, φ g x ≠ x) (x y : ℝ) :
    ∃ g : G, φ g x < y := by
  by_contra hn
  have hbdd : BddBelow (Set.range (fun g : G => φ g x)) := by
    refine ⟨y, ?_⟩
    rintro z ⟨g, rfl⟩
    exact le_of_not_gt (fun h => hn ⟨g, h⟩)
  obtain ⟨g, hg⟩ := hirr (sInf (Set.range (fun g : G => φ g x)))
  exact hg (fixed_sInf φ (Set.range_nonempty _) hbdd (orbit_invariant φ x) g)

private lemma finite_generators_move_right {G : Type*} [Group G] [Group.FG G]
    (φ : G →* (ℝ ≃o ℝ)) (hirr : ∀ x : ℝ, ∃ g : G, φ g x ≠ x) :
    ∃ S : Set G, S.Finite ∧ ∀ x : ℝ, ∃ g ∈ S, x < φ g x := by
  obtain ⟨S, hS, hfin⟩ := Monoid.fg_iff.mp (inferInstance : Monoid.FG G)
  refine ⟨S, hfin, ?_⟩
  intro x
  by_contra hn
  have hle : ∀ g ∈ S, φ g x ≤ x := by
    intro g hg
    exact le_of_not_gt (fun h => hn ⟨g, hg, h⟩)
  have hall : ∀ g : G, φ g x ≤ x := by
    intro g
    refine Submonoid.dense_induction (motive := fun g => φ g x ≤ x) S hS hle ?_ ?_ g
    · rw [φ.map_one]
      exact le_rfl
    · intro g k hg hk
      rw [φ.map_mul]
      exact ((φ g).monotone hk).trans hg
  obtain ⟨g, hg⟩ := orbit_cofinal φ hirr x x
  exact hg.not_ge (hall g)

private lemma exists_compact_transversal {G : Type*} [Group G] [Group.FG G]
    (φ : G →* (ℝ ≃o ℝ)) (hirr : ∀ x : ℝ, ∃ g : G, φ g x ≠ x) :
    ∃ K : Set ℝ, IsCompact K ∧ ∀ s : Set ℝ, IsClosed s → s.Nonempty →
      (∀ (g : G) (x : ℝ), x ∈ s → φ g x ∈ s) → (K ∩ s).Nonempty := by
  obtain ⟨S, hS, hmove⟩ := finite_generators_move_right φ hirr
  obtain ⟨M, hM⟩ := (hS.image (fun g => φ g (0 : ℝ))).bddAbove
  refine ⟨Set.Icc (0 : ℝ) M, isCompact_Icc, ?_⟩
  intro s hs hsn hsi
  obtain ⟨x, hx⟩ := hsn
  obtain ⟨g, hg⟩ := orbit_coinitial φ hirr x 0
  let t := s ∩ Set.Iic (0 : ℝ)
  have htn : t.Nonempty := ⟨φ g x, hsi g x hx, hg.le⟩
  have htb : BddAbove t := ⟨0, fun _ hx => hx.2⟩
  have htc : IsClosed t := hs.inter isClosed_Iic
  let p := sSup t
  have hp : p ∈ t := htc.csSup_mem htn htb
  obtain ⟨k, hk, hpk⟩ := hmove p
  have hkp : φ k p ∈ s := hsi k p hp.1
  have hkp₀ : 0 < φ k p := by
    by_contra hn
    have hh : φ k p ∈ t := ⟨hkp, le_of_not_gt hn⟩
    exact hpk.not_ge (le_csSup htb hh)
  have hkpM : φ k p ≤ M :=
    ((φ k).monotone hp.2).trans (hM ⟨k, hk, rfl⟩)
  exact ⟨φ k p, ⟨hkp₀.le, hkpM⟩, hkp⟩

private lemma exists_minimal_closed_invariant {G : Type*} [Group G] [Group.FG G]
    (φ : G →* (ℝ ≃o ℝ)) (hirr : ∀ x : ℝ, ∃ g : G, φ g x ≠ x) :
    ∃ M : Set ℝ, IsClosed M ∧ M.Nonempty ∧
      (∀ (g : G) (x : ℝ), x ∈ M → φ g x ∈ M) ∧
      ∀ N : Set ℝ, IsClosed N → N.Nonempty →
        (∀ (g : G) (x : ℝ), x ∈ N → φ g x ∈ N) → N ⊆ M → N = M := by
  obtain ⟨K, hK, hKt⟩ := exists_compact_transversal φ hirr
  let F : Set (Set ℝ) := {s | IsClosed s ∧ s.Nonempty ∧
    ∀ (g : G) (x : ℝ), x ∈ s → φ g x ∈ s}
  have hchain : ∀ c ⊆ F, IsChain (· ⊆ ·) c → ∃ L ∈ F, ∀ s ∈ c, L ⊆ s := by
    intro c hc hcc
    rcases c.eq_empty_or_nonempty with hem | hcn
    · subst c
      exact ⟨Set.univ, ⟨isClosed_univ, Set.univ_nonempty, fun _ _ _ => Set.mem_univ _⟩,
        fun _ h => False.elim (Set.notMem_empty _ h)⟩
    · let : Nonempty c := hcn.to_subtype
      let T : c → Set ℝ := fun s => K ∩ s.val
      have htne (s : c) : (T s).Nonempty := hKt s (hc s.property).1
        (hc s.property).2.1 (hc s.property).2.2
      have htd : Directed (· ⊇ ·) T := by
        intro s t
        rcases hcc.total s.property t.property with hst | hts
        · exact ⟨s, Set.Subset.rfl, Set.inter_subset_inter_right K hst⟩
        · exact ⟨t, Set.inter_subset_inter_right K hts, Set.Subset.rfl⟩
      obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed T htd
        htne (fun s => hK.inter_right (hc s.property).1)
        (fun s => hK.isClosed.inter (hc s.property).1)
      refine ⟨⋂ s : c, s.val, ?_, ?_⟩
      · refine ⟨isClosed_iInter (fun s => (hc s.property).1),
          ⟨x, Set.mem_iInter.mpr (fun s => (Set.mem_iInter.mp hx s).2)⟩, ?_⟩
        intro g y hy
        exact Set.mem_iInter.mpr (fun s => (hc s.property).2.2 g y (Set.mem_iInter.mp hy s))
      · intro s hs
        exact Set.iInter_subset (fun s : c => s.val) ⟨s, hs⟩
  obtain ⟨M, hM⟩ := zorn_superset F hchain
  refine ⟨M, hM.prop.1, hM.prop.2.1, hM.prop.2.2, ?_⟩
  intro N hNc hNn hNi hNM
  exact le_antisymm hNM (hM.le_of_le ⟨hNc, hNn, hNi⟩ hNM)

private lemma minimal_orbit_closure {G : Type*} [Group G] (φ : G →* (ℝ ≃o ℝ))
    (M : Set ℝ) (hc : IsClosed M)
    (hinv : ∀ (g : G) (x : ℝ), x ∈ M → φ g x ∈ M)
    (hmin : ∀ N : Set ℝ, IsClosed N → N.Nonempty →
      (∀ (g : G) (x : ℝ), x ∈ N → φ g x ∈ N) → N ⊆ M → N = M)
    (x : ℝ) (hx : x ∈ M) : closure (Set.range (fun g : G => φ g x)) = M := by
  apply hmin _ isClosed_closure (Set.range_nonempty _).closure
  · intro g y hy
    have hsub : Set.range (fun k : G => φ k x) ⊆
        (φ g) ⁻¹' closure (Set.range (fun k : G => φ k x)) :=
      fun z hz => subset_closure (orbit_invariant φ x g z hz)
    exact closure_minimal hsub (isClosed_closure.preimage (φ g).continuous) hy
  · exact closure_minimal (by rintro _ ⟨g, rfl⟩; exact hinv g x hx) hc

private lemma orbit_meets_open {G : Type*} [Group G] (φ : G →* (ℝ ≃o ℝ))
    (M : Set ℝ) (hc : IsClosed M)
    (hinv : ∀ (g : G) (x : ℝ), x ∈ M → φ g x ∈ M)
    (hmin : ∀ N : Set ℝ, IsClosed N → N.Nonempty →
      (∀ (g : G) (x : ℝ), x ∈ N → φ g x ∈ N) → N ⊆ M → N = M)
    (x : ℝ) (hx : x ∈ M) (U : Set ℝ) (hU : IsOpen U) (hUM : (U ∩ M).Nonempty) :
    ∃ g : G, φ g x ∈ U := by
  obtain ⟨y, hyU, hyM⟩ := hUM
  rw [← minimal_orbit_closure φ M hc hinv hmin x hx] at hyM
  obtain ⟨z, hzU, g, rfl⟩ := mem_closure_iff.mp hyM U hU hyU
  exact ⟨g, hzU⟩

private lemma minimal_isolated_discrete {G : Type*} [Group G] (φ : G →* (ℝ ≃o ℝ))
    (M : Set ℝ) (hc : IsClosed M)
    (hinv : ∀ (g : G) (x : ℝ), x ∈ M → φ g x ∈ M)
    (hmin : ∀ N : Set ℝ, IsClosed N → N.Nonempty →
      (∀ (g : G) (x : ℝ), x ∈ N → φ g x ∈ N) → N ⊆ M → N = M)
    (x : ℝ) (_hx : x ∈ M) (U : Set ℝ) (hU : IsOpen U) (hUx : U ∩ M = {x}) :
    IsDiscrete M := by
  apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
  intro y hy
  have hUM : (U ∩ M).Nonempty := hUx ▸ Set.singleton_nonempty x
  obtain ⟨g, hg⟩ := orbit_meets_open φ M hc hinv hmin y hy U hU hUM
  have heq : φ g y = x := by
    have h : φ g y ∈ U ∩ M := ⟨hg, hinv g y hy⟩
    rwa [hUx, Set.mem_singleton_iff] at h
  refine ⟨(φ g) ⁻¹' U, hU.preimage (φ g).continuous, ?_⟩
  ext z
  constructor
  · intro hz
    have h : φ g z ∈ U ∩ M := ⟨hz.1, hinv g z hz.2⟩
    rw [hUx, Set.mem_singleton_iff, ← heq] at h
    exact (φ g).injective h
  · rintro rfl
    exact ⟨hg, hy⟩

private lemma minimal_discrete_or_perfect {G : Type*} [Group G] (φ : G →* (ℝ ≃o ℝ))
    (M : Set ℝ) (hc : IsClosed M)
    (hinv : ∀ (g : G) (x : ℝ), x ∈ M → φ g x ∈ M)
    (hmin : ∀ N : Set ℝ, IsClosed N → N.Nonempty →
      (∀ (g : G) (x : ℝ), x ∈ N → φ g x ∈ N) → N ⊆ M → N = M) :
    IsDiscrete M ∨ Perfect M := by
  by_cases hd : IsDiscrete M
  · exact Or.inl hd
  right
  refine ⟨hc, preperfect_iff_nhds.mpr ?_⟩
  intro x hx U hU
  by_contra hn
  obtain ⟨V, hVU, hVo, hxV⟩ := mem_nhds_iff.mp hU
  apply hd
  apply minimal_isolated_discrete φ M hc hinv hmin x hx V hVo
  ext y
  constructor
  · intro hy
    by_contra hne
    exact hn ⟨y, ⟨hVU hy.1, hy.2⟩, hne⟩
  · rintro rfl
    exact ⟨hxV, hx⟩

private lemma perfect_uncountable (M : Set ℝ) (hM : Perfect M) (hne : M.Nonempty) :
    ¬ M.Countable := by
  intro hct
  obtain ⟨f, hfM, _, hfi⟩ := hM.exists_nat_bool_injection hne
  let : Countable (Set.range f) := hct.mono hfM
  have : Countable (ℕ → Bool) := Function.Injective.countable
    (show Function.Injective (Set.rangeFactorization f) from fun _ _ hh => hfi (congrArg Subtype.val hh))
  obtain ⟨e, he⟩ := countable_iff_exists_surjective.mp this
  obtain ⟨n, hn⟩ := he (fun n => !(e n n))
  have hn' := congrArg (fun u : ℕ → Bool => u n) hn
  exact (Bool.not_eq_self (e n n)).mp hn'.symm

private lemma perfect_has_right_dense_point (M : Set ℝ) (hM : Perfect M) (hne : M.Nonempty) :
    ∃ p ∈ M, ∀ z : ℝ, p < z → ∃ q ∈ M, p < q ∧ q < z := by
  let E : Set ℝ := {p ∈ M | ∃ z, p < z ∧ ∀ q ∈ M, p < q → z ≤ q}
  have hEc : E.Countable := countable_image_lt_image_Ioi_within M id
  have hex : ∃ p ∈ M, p ∉ E := by
    by_contra hn
    apply perfect_uncountable M hM hne
    apply hEc.mono
    intro p hp
    by_contra h
    exact hn ⟨p, hp, h⟩
  obtain ⟨p, hp, he⟩ := hex
  refine ⟨p, hp, fun z hz => ?_⟩
  by_contra hn
  apply he
  refine ⟨hp, z, hz, fun q hq hpq => ?_⟩
  exact le_of_not_gt (fun hqz => hn ⟨q, hq, hpq, hqz⟩)

private lemma perfect_minimal_dense_orbit_order {G : Type*} [Group G] (φ : G →* (ℝ ≃o ℝ))
    (M : Set ℝ) (hpM : Perfect M) (hne : M.Nonempty)
    (hinv : ∀ (g : G) (x : ℝ), x ∈ M → φ g x ∈ M)
    (hmin : ∀ N : Set ℝ, IsClosed N → N.Nonempty →
      (∀ (g : G) (x : ℝ), x ∈ N → φ g x ∈ N) → N ⊆ M → N = M) :
    ∃ p ∈ M, DenselyOrdered (Set.range (fun g : G => φ g p)) := by
  obtain ⟨p, hp, hpd⟩ := perfect_has_right_dense_point M hpM hne
  refine ⟨p, hp, ⟨?_⟩⟩
  rintro ⟨x, g, rfl⟩ ⟨y, k, rfl⟩ hxy
  have hpk : p < φ g⁻¹ (φ k p) := by
    have h := (φ g⁻¹).strictMono hxy
    simpa using h
  obtain ⟨q, hq, hpq, hqk⟩ := hpd _ hpk
  have hq' : φ g q ∈ Set.Ioo (φ g p) (φ k p) := by
    refine ⟨(φ g).strictMono hpq, ?_⟩
    have h := (φ g).strictMono hqk
    simpa using h
  obtain ⟨l, hl⟩ := orbit_meets_open φ M hpM.closed hinv hmin p hp
    (Set.Ioo (φ g p) (φ k p)) isOpen_Ioo ⟨φ g q, hq', hinv g q hq⟩
  exact ⟨⟨φ l p, l, rfl⟩, hl⟩

private lemma extend_equivariant_map {G : Type*} [Group G] (φ ψ : G →* (ℝ ≃o ℝ))
    (s : Set ℝ) (hsi : ∀ (g : G) (x : ℝ), x ∈ s → φ g x ∈ s)
    (hs₁ : ∀ x : ℝ, ∃ y ∈ s, y ≤ x) (hs₂ : ∀ x : ℝ, ∃ y ∈ s, x ≤ y)
    (f : s → ℝ) (hm : Monotone f)
    (he : ∀ (g : G) (x : s), f ⟨φ g x, hsi g x x.property⟩ = ψ g (f x)) :
    ∃ H : ℝ → ℝ, Monotone H ∧ (∀ x : s, H x = f x) ∧
      ∀ (g : G) (x : ℝ), H (φ g x) = ψ g (H x) := by
  let T (x : ℝ) : Set ℝ := {y | ∃ u : s, (u : ℝ) ≤ x ∧ y = f u}
  have hTn (x : ℝ) : (T x).Nonempty := by
    obtain ⟨u, hu, hux⟩ := hs₁ x
    exact ⟨f ⟨u, hu⟩, ⟨u, hu⟩, hux, rfl⟩
  have hTb (x : ℝ) : BddAbove (T x) := by
    obtain ⟨u, hu, hxu⟩ := hs₂ x
    refine ⟨f ⟨u, hu⟩, ?_⟩
    rintro y ⟨v, hv, rfl⟩
    exact hm (hv.trans hxu)
  let H (x : ℝ) := sSup (T x)
  refine ⟨H, ?_, ?_, ?_⟩
  · intro x y hxy
    exact csSup_le_csSup (hTb y) (hTn x) (by rintro z ⟨u, hu, rfl⟩; exact ⟨u, hu.trans hxy, rfl⟩)
  · intro u
    apply le_antisymm
    · exact csSup_le (hTn u) (by rintro y ⟨v, hv, rfl⟩; exact hm hv)
    · exact le_csSup (hTb u) ⟨u, le_rfl, rfl⟩
  · intro g x
    have ht : T (φ g x) = (ψ g) '' T x := by
      ext y
      constructor
      · rintro ⟨u, hu, rfl⟩
        let v : s := ⟨φ g⁻¹ u, hsi g⁻¹ u u.property⟩
        have hgv : φ g v = (u : ℝ) := by simp [v]
        have hvx : (v : ℝ) ≤ x := (φ g).le_iff_le.mp (by rwa [hgv])
        refine ⟨f v, ⟨v, hvx, rfl⟩, ?_⟩
        rw [← he g v]
        congr 1
        exact Subtype.ext hgv
      · rintro ⟨z, ⟨v, hv, rfl⟩, rfl⟩
        exact ⟨⟨φ g v, hsi g v v.property⟩, (φ g).monotone hv, (he g v).symm⟩
    exact (isLUB_csSup (hTn (φ g x)) (hTb (φ g x))).unique
      (ht ▸ (ψ g).isLUB_image'.mpr (isLUB_csSup (hTn x) (hTb x)))

private lemma monotone_surjective (H : ℝ → ℝ) (hm : Monotone H) (hd : DenseRange H) :
    Function.Surjective H := by
  intro t
  obtain ⟨_, ⟨x, rfl⟩, _, hx⟩ := hd.exists_between (show t - 1 < t by linarith)
  obtain ⟨_, ⟨y, rfl⟩, hy, _⟩ := hd.exists_between (show t < t + 1 by linarith)
  exact intermediate_value_univ x y (hm.continuous_of_denseRange hd) ⟨hx.le, hy.le⟩

private lemma onto_closed_set (M S : Set ℝ) (hc : IsClosed M) (hSM : S ⊆ M)
    (hS : ∀ x : ℝ, ∃ s ∈ S, s ≤ x)
    (i : S → ℝ) (hi : DenseRange i) (H : ℝ → ℝ) (hm : Monotone H)
    (he : ∀ s : S, H s = i s) : ∀ t : ℝ, ∃ x ∈ M, H x = t := by
  have hd : DenseRange H := hi.mono (by rintro y ⟨s, rfl⟩; exact ⟨s, he s⟩)
  intro t
  obtain ⟨x, rfl⟩ := monotone_surjective H hm hd t
  let T := M ∩ Set.Iic x
  obtain ⟨s, hs, hsx⟩ := hS x
  have hn : T.Nonempty := ⟨s, hSM hs, hsx⟩
  have hb : BddAbove T := ⟨x, fun _ hu => hu.2⟩
  have hp : sSup T ∈ T := (hc.inter isClosed_Iic).csSup_mem hn hb
  refine ⟨sSup T, hp.1, le_antisymm (hm hp.2) ?_⟩
  by_contra ht
  obtain ⟨_, ⟨q, rfl⟩, hpq, hqx⟩ := hi.exists_between (lt_of_not_ge ht)
  rw [← he q] at hpq hqx
  have hqM : (q : ℝ) ∈ M := hSM q.property
  have hqt : (q : ℝ) ∈ T := ⟨hqM, (hm.reflect_lt hqx).le⟩
  exact (hm.reflect_lt hpq).not_ge (le_csSup hb hqt)

private lemma minimal_model_of_dense_map {G : Type*} [Group G] (φ ψ : G →* (ℝ ≃o ℝ))
    (M S : Set ℝ) (hc : IsClosed M) (hSM : S ⊆ M)
    (hinv : ∀ (g : G) (x : ℝ), x ∈ M → φ g x ∈ M)
    (hmin : ∀ N : Set ℝ, IsClosed N → N.Nonempty →
      (∀ (g : G) (x : ℝ), x ∈ N → φ g x ∈ N) → N ⊆ M → N = M)
    (hS : ∀ x : ℝ, ∃ s ∈ S, s ≤ x)
    (i : S → ℝ) (hi : DenseRange i) (H : ℝ → ℝ) (hm : Monotone H)
    (he : ∀ s : S, H s = i s)
    (hEq : ∀ (g : G) (x : ℝ), H (φ g x) = ψ g (H x)) :
    ∀ x : ℝ, DenseRange (fun g : G => ψ g x) := by
  have hd : DenseRange H := hi.mono (by rintro y ⟨s, rfl⟩; exact ⟨s, he s⟩)
  have hHc := hm.continuous_of_denseRange hd
  have honto := onto_closed_set M S hc hSM hS i hi H hm he
  intro x
  obtain ⟨X, hX, rfl⟩ := honto x
  apply dense_of_exists_between
  intro a b hab
  obtain ⟨t, hat, htb⟩ := exists_between hab
  obtain ⟨Y, hY, hYt⟩ := honto t
  obtain ⟨g, hg⟩ := orbit_meets_open φ M hc hinv hmin X hX
    (H ⁻¹' Set.Ioo a b) (isOpen_Ioo.preimage hHc) ⟨Y, by rw [Set.mem_preimage, hYt]; exact ⟨hat, htb⟩, hY⟩
  rw [Set.mem_preimage, hEq] at hg
  exact ⟨ψ g (H X), ⟨g, rfl⟩, hg⟩

private lemma perfect_minimal_model {G : Type*} [Group G] [Group.FG G]
    (φ : G →* (ℝ ≃o ℝ)) (hirr : ∀ x : ℝ, ∃ g : G, φ g x ≠ x)
    (M : Set ℝ) (hpM : Perfect M) (hne : M.Nonempty)
    (hinv : ∀ (g : G) (x : ℝ), x ∈ M → φ g x ∈ M)
    (hmin : ∀ N : Set ℝ, IsClosed N → N.Nonempty →
      (∀ (g : G) (x : ℝ), x ∈ N → φ g x ∈ N) → N ⊆ M → N = M) :
    ∃ ψ : G →* (ℝ ≃o ℝ), (∀ x : ℝ, DenseRange (fun g : G => ψ g x)) ∧
      ∃ H : ℝ → ℝ, Monotone H ∧ ∀ (g : G) (x : ℝ), H (φ g x) = ψ g (H x) := by
  let : Countable G := countable_group G
  obtain ⟨p, hp, hd⟩ := perfect_minimal_dense_orbit_order φ M hpM hne hinv hmin
  let S := Set.range (fun g : G => φ g p)
  let : Countable S := Set.countable_range _
  let : DenselyOrdered S := hd
  let : Nonempty S := (Set.range_nonempty _).to_subtype
  let : NoMinOrder S := ⟨fun x => by
    obtain ⟨g, hg⟩ := orbit_coinitial φ hirr p x
    exact ⟨⟨φ g p, g, rfl⟩, hg⟩⟩
  let : NoMaxOrder S := ⟨fun x => by
    obtain ⟨g, hg⟩ := orbit_cofinal φ hirr p x
    exact ⟨⟨φ g p, g, rfl⟩, hg⟩⟩
  obtain ⟨e⟩ := Order.iso_of_countable_dense S ℚ
  let i : S ↪o ℝ :=
    { toFun x := (e x : ℝ)
      inj' := fun _ _ h => e.injective (Rat.cast_injective h)
      map_rel_iff' := by intro x y; exact Rat.cast_le.trans e.le_iff_le }
  have hi : DenseRange i := by
    apply Rat.denseRange_cast.mono
    rintro x ⟨q, rfl⟩
    refine ⟨e.symm q, ?_⟩
    change (e (e.symm q) : ℝ) = q
    rw [e.apply_symm_apply]
  have hsi : ∀ (g : G) (x : ℝ), x ∈ S → φ g x ∈ S := orbit_invariant φ p
  let ψ := (OrderCompletion.realize i hi).comp (OrderCompletion.restrict φ S hsi)
  have hψ (g : G) (x : S) : ψ g (i x) = i ⟨φ g x, hsi g x x.property⟩ :=
    OrderCompletion.liftIso_eq i hi _ x
  have hs₁ (x : ℝ) : ∃ y ∈ S, y ≤ x := by
    obtain ⟨g, hg⟩ := orbit_coinitial φ hirr p x
    exact ⟨φ g p, ⟨g, rfl⟩, hg.le⟩
  obtain ⟨H, hHm, hHi, hHe⟩ := extend_equivariant_map φ ψ S hsi hs₁
    (fun x => by obtain ⟨g, hg⟩ := orbit_cofinal φ hirr p x; exact ⟨φ g p, ⟨g, rfl⟩, hg.le⟩)
    i i.monotone (fun g x => (hψ g x).symm)
  have hSM : S ⊆ M := by rintro _ ⟨g, rfl⟩; exact hinv g p hp
  exact ⟨ψ, minimal_model_of_dense_map φ ψ M S hpM.closed hSM hinv hmin hs₁ i hi H hHm hHi hHe,
    H, hHm, hHe⟩

private lemma int_iso_translation (f : ℤ ≃o ℤ) (n : ℤ) : f n = n + f 0 := by
  have hsucc (n : ℤ) : f (n + 1) = f n + 1 := f.map_succ n
  have hpred (n : ℤ) : f (n - 1) = f n - 1 := f.map_pred n
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih => rw [hsucc, ih]; omega
  | pred n ih => rw [hpred, ih]; omega

private noncomputable def intActionOnLine {G : Type*} [Group G] (φ : G →* (ℤ ≃o ℤ)) :
    G →* (ℝ ≃o ℝ) where
  toFun g := OrderIso.addRight (φ g 0 : ℝ)
  map_one' := by
    ext x
    change x + (φ 1 0 : ℝ) = x
    simp
  map_mul' g k := by
    ext x
    change x + (φ (g * k) 0 : ℝ) = (x + (φ k 0 : ℝ)) + (φ g 0 : ℝ)
    rw [map_mul]
    change x + (φ g (φ k 0) : ℝ) = _
    rw [int_iso_translation, Int.cast_add]
    ring

private lemma discrete_model {G : Type*} [Group G] (φ : G →* (ℝ ≃o ℝ))
    (hirr : ∀ x : ℝ, ∃ g : G, φ g x ≠ x)
    (M : Set ℝ) (hc : IsClosed M) (hne : M.Nonempty) (hd : IsDiscrete M)
    (hinv : ∀ (g : G) (x : ℝ), x ∈ M → φ g x ∈ M) :
    ∃ ψ : G →* (ℝ ≃o ℝ), (∀ g : G, ∃ b : ℝ, ∀ x : ℝ, ψ g x = x + b) ∧
      (∀ x : ℝ, ∃ g : G, ψ g x ≠ x) ∧
      ∃ H : ℝ → ℝ, Monotone H ∧ ∀ (g : G) (x : ℝ), H (φ g x) = ψ g (H x) := by
  let : Nonempty M := hne.to_subtype
  have hfm (x y : M) : (Set.Icc x y).Finite := by
    have hf : (M ∩ Set.Icc (x : ℝ) (y : ℝ)).Finite :=
      (isCompact_Icc.inter_left hc).finite (hd.mono Set.inter_subset_left)
    have hf' := hf.preimage (f := (Subtype.val : M → ℝ)) Subtype.val_injective.injOn
    have ht : Subtype.val ⁻¹' (M ∩ Set.Icc (x : ℝ) (y : ℝ)) = Set.Icc x y := by
      ext z
      exact and_iff_right z.property
    rwa [ht] at hf'
  let : LocallyFiniteOrder M := LocallyFiniteOrder.ofFiniteIcc hfm
  let : SuccOrder M := LinearLocallyFiniteOrder.succOrder M
  let : PredOrder M := LinearLocallyFiniteOrder.predOrder M
  let : NoMinOrder M := ⟨fun x => by
    obtain ⟨g, hg⟩ := orbit_coinitial φ hirr x x
    exact ⟨⟨φ g x, hinv g x x.property⟩, hg⟩⟩
  let : NoMaxOrder M := ⟨fun x => by
    obtain ⟨g, hg⟩ := orbit_cofinal φ hirr x x
    exact ⟨⟨φ g x, hinv g x x.property⟩, hg⟩⟩
  let e : M ≃o ℤ := orderIsoIntOfLinearSuccPredArch
  let ρ := (IntervalCoordinates.conjugate e).comp (OrderCompletion.restrict φ M hinv)
  let ψ := intActionOnLine ρ
  have heq (g : G) (x : M) : (e ⟨φ g x, hinv g x x.property⟩ : ℝ) = ψ g (e x) := by
    have ht := int_iso_translation (ρ g) (e x)
    have hρ : ρ g (e x) = e ⟨φ g x, hinv g x x.property⟩ := by
      change e ((OrderCompletion.restrict φ M hinv) g (e.symm (e x))) = _
      rw [e.symm_apply_apply]
      rfl
    rw [hρ] at ht
    change (e ⟨φ g x, hinv g x x.property⟩ : ℝ) = (e x : ℝ) + (ρ g 0 : ℝ)
    exact_mod_cast ht
  have hψirr : ∀ x : ℝ, ∃ g : G, ψ g x ≠ x := by
    intro x
    let u := e.symm 0
    obtain ⟨g, hg⟩ := hirr u
    refine ⟨g, ?_⟩
    intro hh
    have hz : (ρ g 0 : ℝ) = 0 := by
      change x + (ρ g 0 : ℝ) = x at hh
      linarith
    have hz' : ρ g 0 = 0 := by exact_mod_cast hz
    apply hg
    have heq' : e ⟨φ g u, hinv g u u.property⟩ = e u := by
      change ρ g 0 = e (e.symm 0)
      rw [e.apply_symm_apply, hz']
    exact congrArg Subtype.val (e.injective heq')
  obtain ⟨p, hp⟩ := hne
  obtain ⟨H, hHm, _, hHe⟩ := extend_equivariant_map φ ψ M hinv
    (fun x => by obtain ⟨g, hg⟩ := orbit_coinitial φ hirr p x; exact ⟨φ g p, hinv g p hp, hg.le⟩)
    (fun x => by obtain ⟨g, hg⟩ := orbit_cofinal φ hirr p x; exact ⟨φ g p, hinv g p hp, hg.le⟩)
    (fun x => (e x : ℝ)) (fun x y hxy => by
      change (e x : ℝ) ≤ (e y : ℝ)
      exact_mod_cast e.monotone hxy) heq
  exact ⟨ψ, fun g => ⟨ρ g 0, fun _ => rfl⟩, hψirr, H, hHm, hHe⟩

private lemma minimal_model {G : Type*} [Group G] [Group.FG G]
    (φ : G →* (ℝ ≃o ℝ)) (hirr : ∀ x : ℝ, ∃ g : G, φ g x ≠ x) :
    ∃ ψ : G →* (ℝ ≃o ℝ),
      ((∀ x : ℝ, DenseRange (fun g : G => ψ g x)) ∨
        (∀ g : G, ∃ b : ℝ, ∀ x : ℝ, ψ g x = x + b)) ∧
      (∀ x : ℝ, ∃ g : G, ψ g x ≠ x) ∧
      ∃ H : ℝ → ℝ, Monotone H ∧ ∀ (g : G) (x : ℝ), H (φ g x) = ψ g (H x) := by
  obtain ⟨M, hc, hne, hi, hmin⟩ := exists_minimal_closed_invariant φ hirr
  rcases minimal_discrete_or_perfect φ M hc hi hmin with hd | hp
  · obtain ⟨ψ, hψ, hψirr, H, hHm, hHe⟩ := discrete_model φ hirr M hc hne hd hi
    exact ⟨ψ, Or.inr hψ, hψirr, H, hHm, hHe⟩
  · obtain ⟨ψ, hd, H, hHm, hHe⟩ := perfect_minimal_model φ hirr M hp hne hi hmin
    refine ⟨ψ, Or.inl hd, ?_, H, hHm, hHe⟩
    intro x
    obtain ⟨_, ⟨g, rfl⟩, hgt, _⟩ := (hd x).exists_between (show x < x + 1 by linarith)
    exact ⟨g, hgt.ne'⟩

private noncomputable def translationAction {A : Type*} [Group A] (τ : A →* Multiplicative ℝ) :
    A →* (ℝ ≃o ℝ) where
  toFun a := OrderIso.addRight (τ a).toAdd
  map_one' := by
    ext x
    change x + (τ 1).toAdd = x
    simp
  map_mul' a b := by
    ext x
    change x + (τ (a * b)).toAdd = (x + (τ b).toAdd) + (τ a).toAdd
    rw [map_mul]
    change x + ((τ a).toAdd + (τ b).toAdd) = (x + (τ b).toAdd) + (τ a).toAdd
    ring

end LineAction

namespace ArchimedeanCoordinates

private lemma compare_homogeneous {A : Type*} [Group A]
    (τ σ : A →* Multiplicative ℝ) (u : A) (hu : 0 < (τ u).toAdd)
    (hv : 0 < (σ u).toAdd)
    (ho : ∀ a b : A, (τ a).toAdd ≤ (τ b).toAdd ↔ (σ a).toAdd ≤ (σ b).toAdd) :
    ∀ a : A, (σ a).toAdd = (σ u).toAdd / (τ u).toAdd * (τ a).toAdd := by
  intro a
  have hτpow (n : ℕ) : (τ (a ^ n)).toAdd = n * (τ a).toAdd := by simp
  have hσpow (n : ℕ) : (σ (a ^ n)).toAdd = n * (σ a).toAdd := by simp
  have hτzpow (m : ℤ) : (τ (u ^ m)).toAdd = m * (τ u).toAdd := by simp
  have hσzpow (m : ℤ) : (σ (u ^ m)).toAdd = m * (σ u).toAdd := by simp
  have hrat : (σ a).toAdd / (σ u).toAdd = (τ a).toAdd / (τ u).toAdd := by
    apply eq_of_forall_rat_lt_iff_lt
    intro q
    have hden : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
    have hq : (q : ℝ) = (q.num : ℝ) / q.den := by exact q.cast_def
    rw [hq]
    rw [div_lt_div_iff₀ hden hv, div_lt_div_iff₀ hden hu]
    have hlt : (σ (u ^ q.num)).toAdd < (σ (a ^ q.den)).toAdd ↔
        (τ (u ^ q.num)).toAdd < (τ (a ^ q.den)).toAdd := by
      simpa only [not_le] using not_congr (ho (a ^ q.den) (u ^ q.num)).symm
    simpa only [hσzpow, hτzpow, hσpow, hτpow, mul_comm] using hlt
  have ht := (div_eq_div_iff hv.ne' hu.ne').mp hrat
  calc
    (σ a).toAdd = ((σ u).toAdd * (τ a).toAdd) / (τ u).toAdd := by
      apply (eq_div_iff hu.ne').mpr
      nlinarith [ht]
    _ = (σ u).toAdd / (τ u).toAdd * (τ a).toAdd := by ring

end ArchimedeanCoordinates

namespace NormalTranslation

private lemma affine_from_dense_graph {A : Type*} (p : A → ℝ) (t : A → ℝ) (hd : DenseRange t)
    (H K : ℝ → ℝ) (hH : Monotone H) (hK : Monotone K)
    (a b : ℝ) (ha : 0 < a) (hHp : ∀ u : A, H (p u) = t u)
    (hKp : ∀ u : A, K (p u) = a * t u + b) :
    ∀ x : ℝ, K x = a * H x + b := by
  intro x
  apply le_antisymm
  · by_contra hn
    have hlt : H x < (K x - b) / a := (lt_div_iff₀ ha).mpr (by nlinarith)
    obtain ⟨_, ⟨u, rfl⟩, hu₀, hu₁⟩ := hd.exists_between hlt
    have hxp : x < p u := hH.reflect_lt (by rwa [hHp])
    have ht := hK hxp.le
    rw [hKp] at ht
    have ht' := (lt_div_iff₀ ha).mp hu₁
    nlinarith
  · by_contra hn
    have hlt : (K x - b) / a < H x := (div_lt_iff₀ ha).mpr (by nlinarith)
    obtain ⟨_, ⟨u, rfl⟩, hu₀, hu₁⟩ := hd.exists_between hlt
    have hpx : p u < x := hH.reflect_lt (by rwa [hHp])
    have ht := hK hpx.le
    rw [hKp] at ht
    have ht' := (div_lt_iff₀ ha).mp hu₀
    nlinarith

private lemma conjugate_scale {G : Type*} [Group G] (φ : G →* (ℝ ≃o ℝ))
    (A : Subgroup G) [A.Normal]
    (hfree : ∀ a : A, (∃ x : ℝ, φ a x = x) → a = 1)
    (τ : A →* Multiplicative ℝ)
    (horder : ∀ a b : A, (τ a).toAdd ≤ (τ b).toAdd ↔ φ a 0 ≤ φ b 0)
    (u : A) (hu : 0 < (τ u).toAdd) :
    ∀ g : G, ∃ c : ℝ, 0 < c ∧ ∀ a : A,
      (τ (MulAut.conjNormal (H := A) g a)).toAdd = c * (τ a).toAdd := by
  let ρ := φ.comp A.subtype
  have horderne : (τ (1 : A)).toAdd = 0 := by simp
  intro g
  let e := MulAut.conjNormal (H := A) g
  let σ := τ.comp e.toMonoidHom
  have ho : ∀ a b : A, (τ a).toAdd ≤ (τ b).toAdd ↔ (σ a).toAdd ≤ (σ b).toAdd := by
    intro a b
    change (τ a).toAdd ≤ (τ b).toAdd ↔ (τ (e a)).toAdd ≤ (τ (e b)).toAdd
    rw [horder, horder]
    change φ a 0 ≤ φ b 0 ↔ φ (g * (a : G) * g⁻¹) 0 ≤ φ (g * (b : G) * g⁻¹) 0
    simp only [map_mul, map_inv, RelIso.coe_mul, Function.comp_apply, (φ g).le_iff_le]
    exact ⟨LineAction.free_compare ρ hfree a b 0 ((φ g)⁻¹ 0),
      LineAction.free_compare ρ hfree a b ((φ g)⁻¹ 0) 0⟩
  have hv : 0 < (σ u).toAdd := by
    have ht : ¬ (σ u).toAdd ≤ (σ 1).toAdd :=
      (not_congr (ho u 1)).mp (by simpa using hu.not_ge)
    simpa using lt_of_not_ge ht
  refine ⟨(σ u).toAdd / (τ u).toAdd, div_pos hv hu, ?_⟩
  have ht := ArchimedeanCoordinates.compare_homogeneous (A := A) τ σ u hu hv ho
  exact ht

private noncomputable def affine (a b : ℝ) (ha : 0 < a) : ℝ ≃o ℝ :=
  (OrderIso.mulLeft₀ a ha).trans (OrderIso.addRight b)

private lemma free_normal_dense_affine {G : Type*} [Group G] (φ : G →* (ℝ ≃o ℝ))
    (A : Subgroup G) [A.Normal]
    (hfree : ∀ a : A, (∃ x : ℝ, φ a x = x) → a = 1)
    (hirr : ∀ x : ℝ, ∃ a : A, φ a x ≠ x)
    (τ : A →* Multiplicative ℝ) (_hτi : Function.Injective τ)
    (hτo : ∀ a b : A, (τ a).toAdd ≤ (τ b).toAdd ↔ φ a 0 ≤ φ b 0)
    (hτd : DenseRange (fun a : A => (τ a).toAdd)) :
    ∃ ψ : G →* (ℝ ≃o ℝ), (∀ g : G, AffineAction.IsAffine (ψ g)) ∧
      (∀ x : ℝ, ∃ g : G, ψ g x ≠ x) ∧
      ∃ H : ℝ → ℝ, Monotone H ∧ Function.Surjective H ∧
        ∀ (g : G) (x : ℝ), H (φ g x) = ψ g (H x) := by
  let ρ := φ.comp A.subtype
  let S := Set.range (fun a : A => φ a 0)
  let j : A ≃ S := Equiv.ofBijective (Set.rangeFactorization (fun a : A => φ a 0))
    ⟨fun a b h => LineAction.free_evaluation_injective ρ hfree 0 (congrArg Subtype.val h),
      Set.rangeFactorization_surjective⟩
  let F : S → ℝ := fun x => (τ (j.symm x)).toAdd
  have hF (a : A) : F (j a) = (τ a).toAdd := by simp [F]
  have hFm : Monotone F := by
    intro x y hxy
    apply (hτo _ _).mpr
    change ((j (j.symm x)) : ℝ) ≤ (j (j.symm y) : ℝ)
    simpa using hxy
  have hsi : ∀ (g : A) (x : ℝ), x ∈ S → ρ g x ∈ S := LineAction.orbit_invariant ρ 0
  have hEq (a : A) (x : S) : F ⟨ρ a x, hsi a x x.property⟩ = LineAction.translationAction τ a (F x) := by
    obtain ⟨b, rfl⟩ := j.surjective x
    have he : (⟨ρ a (j b), hsi a (j b) (j b).property⟩ : S) = j (a * b) := by
      apply Subtype.ext
      change ρ a (ρ b 0) = ρ (a * b) 0
      rw [map_mul]
      rfl
    rw [he, hF, hF]
    change (τ (a * b)).toAdd = (τ b).toAdd + (τ a).toAdd
    simp [map_mul, add_comm]
  obtain ⟨H, hHm, hHf, hHe⟩ := LineAction.extend_equivariant_map ρ (LineAction.translationAction τ) S hsi
    (fun x => by obtain ⟨a, ha⟩ := LineAction.orbit_coinitial ρ hirr 0 x; exact ⟨ρ a 0, ⟨a, rfl⟩, ha.le⟩)
    (fun x => by obtain ⟨a, ha⟩ := LineAction.orbit_cofinal ρ hirr 0 x; exact ⟨ρ a 0, ⟨a, rfl⟩, ha.le⟩)
    F hFm hEq
  have hHp : ∀ a : A, H (φ a 0) = (τ a).toAdd := fun a => (hHf (j a)).trans (hF a)
  have hHd : DenseRange H := hτd.mono (by rintro _ ⟨a, rfl⟩; exact ⟨φ a 0, hHp a⟩)
  have hHs : Function.Surjective H := LineAction.monotone_surjective H hHm hHd
  obtain ⟨_, ⟨u, rfl⟩, hu, _⟩ := hτd.exists_between (show (0 : ℝ) < 1 from zero_lt_one)
  have hsc := conjugate_scale φ A hfree τ hτo u hu
  choose c hc hct using hsc
  have hHact (g : G) (x : ℝ) : H (φ g x) = c g * H x + H (φ g 0) := by
    apply affine_from_dense_graph (fun a : A => φ a 0) (fun a => (τ a).toAdd) hτd H
      (fun x => H (φ g x)) hHm (hHm.comp (φ g).monotone) (c g) (H (φ g 0)) (hc g) hHp
    intro a
    let b := MulAut.conjNormal (H := A) g a
    have hga : φ g (φ a 0) = φ b (φ g 0) := by
      change φ g (φ a 0) = φ (g * (a : G) * g⁻¹) (φ g 0)
      simp only [map_mul, map_inv, RelIso.coe_mul, Function.comp_apply, RelIso.inv_apply_self]
    rw [hga]
    have ht := hHe b (φ g 0)
    change H (φ b (φ g 0)) = H (φ g 0) + (τ b).toAdd at ht
    rw [ht, hct]
    ring
  let ψ : G →* (ℝ ≃o ℝ) :=
    { toFun g := affine (c g) (H (φ g 0)) (hc g)
      map_one' := by
        ext x
        obtain ⟨x, rfl⟩ := hHs x
        change c 1 * H x + H (φ 1 0) = H x
        rw [← hHact, map_one, RelIso.one_apply]
      map_mul' g k := by
        ext x
        obtain ⟨x, rfl⟩ := hHs x
        change c (g * k) * H x + H (φ (g * k) 0) =
          c g * (c k * H x + H (φ k 0)) + H (φ g 0)
        rw [← hHact, ← hHact, ← hHact, map_mul]
        rfl }
  refine ⟨ψ, fun g => ⟨c g, H (φ g 0), hc g, fun _ => rfl⟩, ?_, H, hHm, hHs, hHact⟩
  intro x
  obtain ⟨y, rfl⟩ := hHs x
  refine ⟨(u : G), ?_⟩
  have ht := hHe u y
  change H (φ u y) = H y + (τ u).toAdd at ht
  change c u * H y + H (φ u 0) ≠ H y
  rw [← hHact, ht]
  exact (lt_add_of_pos_right (H y) hu).ne'

end NormalTranslation

namespace SupportIntervals

private structure Moving (f : ℝ ≃o ℝ) (l r : ℝ) : Prop where
  lt : l < r
  left_fixed : f l = l
  right_fixed : f r = r
  no_fixed : ∀ x : ℝ, l < x → x < r → f x ≠ x

private lemma exists_moving (f : ℝ ≃o ℝ) (p : ℝ) (hp : f p ≠ p)
    (hleft : ∃ l : ℝ, l < p ∧ f l = l) (hright : ∃ r : ℝ, p < r ∧ f r = r) :
    ∃ l r : ℝ, l < p ∧ p < r ∧ Moving f l r := by
  let L := {x : ℝ | f x = x ∧ x ≤ p}
  let R := {x : ℝ | f x = x ∧ p ≤ x}
  have hLc : IsClosed L := (isClosed_eq f.continuous continuous_id).inter isClosed_Iic
  have hRc : IsClosed R := (isClosed_eq f.continuous continuous_id).inter isClosed_Ici
  have hLn : L.Nonempty := by obtain ⟨x, hx, hf⟩ := hleft; exact ⟨x, hf, hx.le⟩
  have hRn : R.Nonempty := by obtain ⟨x, hx, hf⟩ := hright; exact ⟨x, hf, hx.le⟩
  have hLb : BddAbove L := ⟨p, fun _ h => h.2⟩
  have hRb : BddBelow R := ⟨p, fun _ h => h.2⟩
  have hl := hLc.csSup_mem hLn hLb
  have hr := hRc.csInf_mem hRn hRb
  have hlp : sSup L < p := lt_of_le_of_ne hl.2 (by intro h; exact hp (h ▸ hl.1))
  have hpr : p < sInf R := lt_of_le_of_ne hr.2 (by intro h; exact hp (h ▸ hr.1))
  refine ⟨sSup L, sInf R, hlp, hpr, ⟨hlp.trans hpr, hl.1, hr.1, ?_⟩⟩
  intro x hlx hxr hfx
  rcases le_total x p with hxp | hpx
  · exact hlx.not_ge (le_csSup hLb ⟨hfx, hxp⟩)
  · exact hxr.not_ge (csInf_le hRb ⟨hfx, hpx⟩)

private lemma positive_or_negative (f : ℝ ≃o ℝ) (l r : ℝ) (h : Moving f l r) :
    (∀ x : ℝ, l < x → x < r → x < f x) ∨
      (∀ x : ℝ, l < x → x < r → f x < x) := by
  obtain ⟨p, hlp, hpr⟩ := exists_between h.lt
  have hc : Continuous (fun x : ℝ => f x - x) := f.continuous.sub continuous_id
  have hmix : ∀ x y : ℝ, x ∈ Set.Ioo l r → y ∈ Set.Ioo l r →
      f x < x → y < f y → False := by
    intro x y hx hy hfx hfy
    obtain ⟨z, hzI, hz⟩ := isPreconnected_Ioo.intermediate_value hx hy hc.continuousOn
      (show (0 : ℝ) ∈ Set.Icc (f x - x) (f y - y) from
        ⟨(sub_neg.mpr hfx).le, (sub_pos.mpr hfy).le⟩)
    exact h.no_fixed z hzI.1 hzI.2 (sub_eq_zero.mp hz)
  rcases lt_or_gt_of_ne (h.no_fixed p hlp hpr) with hneg | hpos
  · exact Or.inr (fun x hlx hxr =>
      (lt_or_gt_of_ne (h.no_fixed x hlx hxr)).resolve_right
        (fun hx => hmix p x ⟨hlp, hpr⟩ ⟨hlx, hxr⟩ hneg hx))
  · exact Or.inl (fun x hlx hxr =>
      (lt_or_gt_of_ne (h.no_fixed x hlx hxr)).resolve_left
        (fun hx => hmix x p ⟨hlx, hxr⟩ ⟨hlp, hpr⟩ hx hpos))

private lemma inverse (f : ℝ ≃o ℝ) (l r : ℝ) (h : Moving f l r) : Moving f⁻¹ l r where
  lt := h.lt
  left_fixed := by apply f.injective; rw [RelIso.apply_inv_self, h.left_fixed]
  right_fixed := by apply f.injective; rw [RelIso.apply_inv_self, h.right_fixed]
  no_fixed x hlx hxr heq := h.no_fixed x hlx hxr (by
    have ht := congrArg f heq
    rw [RelIso.apply_inv_self] at ht
    exact ht.symm)

private lemma conjugate (f k : ℝ ≃o ℝ) (l r : ℝ) (h : Moving f l r) :
    Moving (k * f * k⁻¹) (k l) (k r) where
  lt := k.strictMono h.lt
  left_fixed := by simp [h.left_fixed]
  right_fixed := by simp [h.right_fixed]
  no_fixed x hlx hxr heq := by
    have hx₀ : l < k⁻¹ x := by
      have ht := k⁻¹.strictMono hlx
      simpa using ht
    have hx₁ : k⁻¹ x < r := by
      have ht := k⁻¹.strictMono hxr
      simpa using ht
    apply h.no_fixed (k⁻¹ x) hx₀ hx₁
    have ht := congrArg (fun y : ℝ => k⁻¹ y) heq
    simpa only [RelIso.coe_mul, Function.comp_apply, RelIso.inv_apply_self] using ht

private lemma pow_below (f : ℝ ≃o ℝ) (r x : ℝ) (hfr : f r = r) (hx : x < r) (n : ℕ) :
    (f ^ n) x < r := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    rw [pow_succ']
    exact (f.strictMono ih).trans_eq hfr

private lemma supremum_orbit (f : ℝ ≃o ℝ) (l r : ℝ) (h : Moving f l r)
    (hpos : ∀ x : ℝ, l < x → x < r → x < f x)
    (x : ℝ) (hlx : l < x) (hxr : x < r) :
    sSup (Set.range (fun n : ℕ => (f ^ n) x)) = r := by
  let S := Set.range (fun n : ℕ => (f ^ n) x)
  have hn : S.Nonempty := Set.range_nonempty _
  have hb : BddAbove S := ⟨r, by rintro _ ⟨n, rfl⟩; exact (pow_below f r x h.right_fixed hxr n).le⟩
  have hp₀ : x ≤ sSup S := le_csSup hb ⟨0, rfl⟩
  have hp₁ : sSup S ≤ r := csSup_le hn (by
    rintro _ ⟨n, rfl⟩
    exact (pow_below f r x h.right_fixed hxr n).le)
  apply le_antisymm hp₁
  by_contra ht
  have hpr : sSup S < r := lt_of_not_ge ht
  have hfp := hpos (sSup S) (hlx.trans_le hp₀) hpr
  have hL := f.isLUB_image'.mpr (isLUB_csSup hn hb)
  have hU : sSup S ∈ upperBounds (f '' S) := by
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    apply le_csSup hb
    refine ⟨n + 1, ?_⟩
    change (f ^ (n + 1)) x = f ((f ^ n) x)
    rw [pow_succ']
    rfl
  exact hfp.not_ge (hL.2 hU)

private lemma commute_fixed_endpoint (f k : ℝ ≃o ℝ) (hcomm : Commute f k)
    (l r : ℝ) (hf : Moving f l r) (x : ℝ) (hlx : l < x) (hxr : x < r)
    (hkx : k x = x) : k r = r := by
  have hpositive (f : ℝ ≃o ℝ) (hf : Moving f l r) (hcomm : Commute f k)
      (hpos : ∀ y : ℝ, l < y → y < r → y < f y) : k r = r := by
    let S := Set.range (fun n : ℕ => (f ^ n) x)
    have hS : S ⊆ {y | k y = y} := by
      rintro _ ⟨n, rfl⟩
      have ht : (k * f ^ n) x = (f ^ n * k) x :=
        congrArg (fun f : ℝ ≃o ℝ => f x) (hcomm.symm.pow_right n).eq
      simpa [hkx] using ht
    have hSn : S.Nonempty := Set.range_nonempty _
    have hSb : BddAbove S := ⟨r, by rintro _ ⟨n, rfl⟩; exact (pow_below f r x hf.right_fixed hxr n).le⟩
    have ht := closure_minimal hS (isClosed_eq k.continuous continuous_id)
      (csSup_mem_closure hSn hSb)
    have hs := supremum_orbit f l r hf hpos x hlx hxr
    rwa [hs] at ht
  rcases positive_or_negative f l r hf with hp | hn
  · exact hpositive f hf hcomm hp
  · apply hpositive f⁻¹ (inverse f l r hf) hcomm.inv_left
    intro y hly hyr
    have hl : l < f⁻¹ y := by
      have ht := f⁻¹.strictMono hly
      simpa [(inverse f l r hf).left_fixed] using ht
    have hr : f⁻¹ y < r := by
      have ht := f⁻¹.strictMono hyr
      simpa [(inverse f l r hf).right_fixed] using ht
    have ht := hn (f⁻¹ y) hl hr
    simpa using ht

private lemma no_crossing (f k : ℝ ≃o ℝ) (hcomm : Commute f k)
    (l r u v : ℝ) (hf : Moving f l r) (hk : Moving k u v) :
    ¬ (l < u ∧ u < r ∧ r < v) := by
  rintro ⟨hlu, hur, hrv⟩
  exact hk.no_fixed r hur hrv (commute_fixed_endpoint f k hcomm l r hf u hlu hur hk.left_fixed)

private lemma crossfree (f k : ℝ ≃o ℝ) (hcomm : Commute f k)
    (l r u v : ℝ) (hf : Moving f l r) (hk : Moving k u v) :
    (Set.Ioo l r ⊆ Set.Ioo u v) ∨ (Set.Ioo u v ⊆ Set.Ioo l r) ∨
      Disjoint (Set.Ioo l r) (Set.Ioo u v) := by
  by_cases hru : r ≤ u
  · exact Or.inr (Or.inr (Set.disjoint_left.mpr (fun x hx hy => (hx.2.trans_le hru).not_ge hy.1.le)))
  by_cases hvl : v ≤ l
  · exact Or.inr (Or.inr (Set.disjoint_left.mpr (fun x hx hy => (hy.2.trans_le hvl).not_ge hx.1.le)))
  rcases le_total l u with hlu | hul
  · by_cases hvr : v ≤ r
    · exact Or.inr (Or.inl (Set.Ioo_subset_Ioo hlu hvr))
    · have hnc := no_crossing f k hcomm l r u v hf hk
      have he : l = u := le_antisymm hlu (le_of_not_gt (fun ht => hnc ⟨ht, lt_of_not_ge hru, lt_of_not_ge hvr⟩))
      exact Or.inl (Set.Ioo_subset_Ioo he.ge (le_of_not_gt (fun ht => hvr ht.le)))
  · by_cases hrv : r ≤ v
    · exact Or.inl (Set.Ioo_subset_Ioo hul hrv)
    · have hnc := no_crossing k f hcomm.symm u v l r hk hf
      have he : u = l := le_antisymm hul (le_of_not_gt (fun ht => hnc ⟨ht, lt_of_not_ge hvl, lt_of_not_ge hrv⟩))
      exact Or.inr (Or.inl (Set.Ioo_subset_Ioo he.ge (le_of_not_gt (fun ht => hrv ht.le))))

private lemma commute_preserves_component (f k : ℝ ≃o ℝ) (hcomm : Commute f k)
    (l r : ℝ) (h : Moving f l r) (x : ℝ) (hlx : l < x) (hxr : x < r)
    (hkx₀ : l < k x) (hkx₁ : k x < r) : k l = l ∧ k r = r := by
  have hkl : f (k l) = k l := by
    have ht := congrArg (fun f : ℝ ≃o ℝ => f l) hcomm
    simpa [h.left_fixed] using ht
  have hkr : f (k r) = k r := by
    have ht := congrArg (fun f : ℝ ≃o ℝ => f r) hcomm
    simpa [h.right_fixed] using ht
  have hleft : k l ≤ l := by
    by_contra hn
    exact h.no_fixed (k l) (lt_of_not_ge hn) ((k.strictMono hlx).trans hkx₁) hkl
  have hright : r ≤ k r := by
    by_contra hn
    exact h.no_fixed (k r) (hkx₀.trans (k.strictMono hxr)) (lt_of_not_ge hn) hkr
  have hinv : Moving f (k l) (k r) := by
    have hconj := conjugate f k l r h
    have heq : k * f * k⁻¹ = f := by rw [hcomm.symm.eq, mul_inv_cancel_right]
    rwa [heq] at hconj
  have hleft' : l ≤ k l := by
    by_contra hn
    exact hinv.no_fixed l (lt_of_not_ge hn) (hlx.trans (hxr.trans_le hright)) h.left_fixed
  have hright' : k r ≤ r := by
    by_contra hn
    exact hinv.no_fixed r (hleft.trans_lt (hlx.trans hxr)) (lt_of_not_ge hn) h.right_fixed
  exact ⟨le_antisymm hleft hleft', le_antisymm hright' hright⟩

end SupportIntervals

namespace MinimalNormalAction

private lemma invariant_fixed_set {G : Type*} [Group G] (φ : G →* (ℝ ≃o ℝ))
    (N : Subgroup G) [N.Normal] (x : ℝ) (hx : ∀ n : N, φ n x = x) (g : G) :
    ∀ n : N, φ n (φ g x) = φ g x := by
  intro n
  let m := (MulAut.conjNormal (H := N) g).symm n
  have hm := hx m
  have he : (n : G) * g = g * (m : G) := by
    rw [show m = (MulAut.conjNormal (H := N) g).symm n from rfl,
      MulAut.conjNormal_symm_apply]
    simp [mul_assoc]
  calc
    φ n (φ g x) = φ ((n : G) * g) x := by rw [map_mul]; rfl
    _ = φ (g * (m : G)) x := by rw [he]
    _ = φ g (φ m x) := by rw [map_mul]; rfl
    _ = φ g x := by rw [hm]

private lemma no_common_fixed {G : Type*} [Group G] (φ : G →* (ℝ ≃o ℝ))
    (hdense : ∀ x : ℝ, DenseRange (fun g : G => φ g x)) (hfaith : Function.Injective φ)
    (N : Subgroup G) [N.Normal] (hn : ∃ n : N, n ≠ 1) :
    ∀ x : ℝ, ∃ n : N, φ n x ≠ x := by
  intro x
  by_contra hn'
  have hfixed : ∀ n : N, φ n x = x := by
    intro n
    by_contra h
    exact hn' ⟨n, h⟩
  obtain ⟨n, hn⟩ := hn
  have he : (φ n : ℝ → ℝ) = id := (hdense x).equalizer (φ n).continuous continuous_id (by
    funext g
    exact invariant_fixed_set φ N x hfixed g n)
  apply hn
  apply Subtype.ext
  apply hfaith
  ext y
  simpa using congrFun he y

end MinimalNormalAction

namespace LineLamination

private def CrossFree (l r u v : ℝ) : Prop :=
  (u ≤ l ∧ r ≤ v) ∨ (l ≤ u ∧ v ≤ r) ∨ r ≤ u ∨ v ≤ l

private lemma crossfree_of_sets (l r u v : ℝ) (hlr : l < r) (huv : u < v)
    (h : (Set.Ioo l r ⊆ Set.Ioo u v) ∨ (Set.Ioo u v ⊆ Set.Ioo l r) ∨
      Disjoint (Set.Ioo l r) (Set.Ioo u v)) : CrossFree l r u v := by
  rcases h with h | h | h
  · exact Or.inl ((Set.Ioo_subset_Ioo_iff hlr).mp h)
  · exact Or.inr (Or.inl ((Set.Ioo_subset_Ioo_iff huv).mp h))
  · by_cases hru : r ≤ u
    · exact Or.inr (Or.inr (Or.inl hru))
    · right; right; right
      by_contra hvl
      have hmax : max l u < min r v := by
        exact max_lt (lt_min hlr (lt_of_not_ge hvl)) (lt_min (lt_of_not_ge hru) huv)
      obtain ⟨x, hx₀, hx₁⟩ := exists_between hmax
      exact Set.disjoint_left.mp h
        ⟨(le_max_left _ _).trans_lt hx₀, hx₁.trans_le (min_le_left _ _)⟩
        ⟨(le_max_right _ _).trans_lt hx₀, hx₁.trans_le (min_le_right _ _)⟩

private lemma sets_of_crossfree (l r u v : ℝ) (h : CrossFree l r u v) :
    (Set.Ioo l r ⊆ Set.Ioo u v) ∨ (Set.Ioo u v ⊆ Set.Ioo l r) ∨
      Disjoint (Set.Ioo l r) (Set.Ioo u v) := by
  rcases h with h | h | h | h
  · exact Or.inl (Set.Ioo_subset_Ioo h.1 h.2)
  · exact Or.inr (Or.inl (Set.Ioo_subset_Ioo h.1 h.2))
  · exact Or.inr (Or.inr (Set.disjoint_left.mpr (fun _ hx hy => (hx.2.trans_le h).not_ge hy.1.le)))
  · exact Or.inr (Or.inr (Set.disjoint_left.mpr (fun _ hx hy => (hy.2.trans_le h).not_ge hx.1.le)))

private abbrev Leaf := {p : ℝ × ℝ // p.1 < p.2}

private def interval (l : Leaf) : Set ℝ := Set.Ioo l.val.1 l.val.2

private def mapLeaf (f : ℝ ≃o ℝ) (l : Leaf) : Leaf :=
  ⟨(f l.val.1, f l.val.2), f.strictMono l.property⟩

private lemma covering_of_minimal {G : Type*} [Group G] (φ : G →* (ℝ ≃o ℝ))
    (hdense : ∀ x : ℝ, DenseRange (fun g : G => φ g x)) (S : Set Leaf) (hne : S.Nonempty)
    (hS : ∀ (g : G) (l : Leaf), l ∈ S → mapLeaf (φ g) l ∈ S) :
    ∀ x : ℝ, ∃ l ∈ S, x ∈ interval l := by
  intro x
  obtain ⟨l, hl⟩ := hne
  obtain ⟨_, ⟨g, rfl⟩, hg⟩ := (hdense x).exists_between l.property
  refine ⟨mapLeaf (φ g⁻¹) l, hS g⁻¹ l hl, ?_⟩
  have h₁ := (φ g⁻¹).strictMono hg.1
  have h₂ := (φ g⁻¹).strictMono hg.2
  exact ⟨by simpa [interval, mapLeaf] using h₁, by simpa [interval, mapLeaf] using h₂⟩

private lemma containing_leaves_cover (S : Set Leaf)
    (hcover : ∀ x : ℝ, ∃ l ∈ S, x ∈ interval l)
    (hcf : ∀ l ∈ S, ∀ k ∈ S, CrossFree l.val.1 l.val.2 k.val.1 k.val.2)
    (l : Leaf) (hl : l ∈ S) :
    (⋃ k ∈ S, ⋃ (_ : interval l ⊆ interval k), interval k) = Set.univ := by
  let U := ⋃ k ∈ S, ⋃ (_ : interval l ⊆ interval k), interval k
  have hUo : IsOpen U := isOpen_iUnion (fun k => isOpen_iUnion (fun _ => isOpen_iUnion
    (fun _ => isOpen_Ioo)))
  have hLn : (interval l).Nonempty := Set.nonempty_Ioo.mpr l.property
  have hUn : U.Nonempty := hLn.mono (by
    intro x hx
    exact Set.mem_iUnion.mpr ⟨l, Set.mem_iUnion.mpr ⟨hl, Set.mem_iUnion.mpr ⟨Set.Subset.rfl, hx⟩⟩⟩)
  have hUt : ∀ k ∈ S, (U ∩ interval k).Nonempty → interval k ⊆ U := by
    intro k hk hInt
    obtain ⟨x, hxU, hxk⟩ := hInt
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hxU
    obtain ⟨hjS, hj⟩ := Set.mem_iUnion.mp hj
    obtain ⟨hlj, hxj⟩ := Set.mem_iUnion.mp hj
    rcases sets_of_crossfree _ _ _ _ (hcf j hjS k hk) with h | h | h
    · intro y hy
      exact Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨hk,
        Set.mem_iUnion.mpr ⟨hlj.trans h, hy⟩⟩⟩
    · intro y hy
      exact Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨hjS,
        Set.mem_iUnion.mpr ⟨hlj, h hy⟩⟩⟩
    · exact False.elim (Set.disjoint_left.mp h hxj hxk)
  have hUc : IsClosed U := by
    rw [← isOpen_compl_iff]
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    obtain ⟨k, hk, hxk⟩ := hcover x
    apply Filter.mem_of_superset (isOpen_Ioo.mem_nhds hxk)
    intro y hy hyU
    exact hx (hUt k hk ⟨y, hyU, hy⟩ hxk)
  exact IsClopen.eq_univ ⟨hUc, hUo⟩ hUn

private lemma compactly_contains_leaf (S : Set Leaf)
    (hcover : ∀ x : ℝ, ∃ l ∈ S, x ∈ interval l)
    (hcf : ∀ l ∈ S, ∀ k ∈ S, CrossFree l.val.1 l.val.2 k.val.1 k.val.2)
    (l : Leaf) (hl : l ∈ S) :
    ∃ k ∈ S, k.val.1 < l.val.1 ∧ l.val.2 < k.val.2 := by
  have hU := containing_leaves_cover S hcover hcf l hl
  have hx : l.val.1 ∈ (⋃ k ∈ S, ⋃ (_ : interval l ⊆ interval k), interval k) := by
    rw [hU]; trivial
  have hy : l.val.2 ∈ (⋃ k ∈ S, ⋃ (_ : interval l ⊆ interval k), interval k) := by
    rw [hU]; trivial
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hx
  obtain ⟨hkS, hk⟩ := Set.mem_iUnion.mp hk
  obtain ⟨hlk, hxl⟩ := Set.mem_iUnion.mp hk
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hy
  obtain ⟨hjS, hj⟩ := Set.mem_iUnion.mp hj
  obtain ⟨hlj, hyr⟩ := Set.mem_iUnion.mp hj
  rcases hcf k hkS j hjS with h | h | h | h
  · exact ⟨j, hjS, h.1.trans_lt hxl.1, hyr.2⟩
  · exact ⟨k, hkS, hxl.1, hyr.2.trans_le h.2⟩
  · obtain ⟨p, hp⟩ := Set.nonempty_Ioo.mpr l.property
    exact False.elim ((hlk hp).2.trans_le h |>.not_ge (hlj hp).1.le)
  · obtain ⟨p, hp⟩ := Set.nonempty_Ioo.mpr l.property
    exact False.elim ((hlj hp).2.trans_le h |>.not_ge (hlk hp).1.le)

private lemma seed_has_expanding_translate {G : Type*} [Group G] (φ : G →* (ℝ ≃o ℝ))
    (hdense : ∀ x : ℝ, DenseRange (fun g : G => φ g x)) (l : Leaf)
    (hseed : ∀ g : G, CrossFree l.val.1 l.val.2 (φ g l.val.1) (φ g l.val.2)) :
    ∃ g : G, φ g l.val.1 < l.val.1 ∧ l.val.2 < φ g l.val.2 := by
  let S := Set.range (fun g : G => mapLeaf (φ g) l)
  have hinv : ∀ (g : G) (k : Leaf), k ∈ S → mapLeaf (φ g) k ∈ S := by
    rintro g k ⟨h, rfl⟩
    refine ⟨g * h, ?_⟩
    apply Subtype.ext
    simp [mapLeaf, map_mul]
  have hcf : ∀ j ∈ S, ∀ k ∈ S, CrossFree j.val.1 j.val.2 k.val.1 k.val.2 := by
    rintro j ⟨g, rfl⟩ k ⟨h, rfl⟩
    have ht := hseed (g⁻¹ * h)
    have he (x : ℝ) : φ g (φ (g⁻¹ * h) x) = φ h x := by simp [map_mul]
    rcases ht with ht | ht | ht | ht
    · left
      exact ⟨by simpa [mapLeaf, he] using (φ g).monotone ht.1,
        by simpa [mapLeaf, he] using (φ g).monotone ht.2⟩
    · right; left
      exact ⟨by simpa [mapLeaf, he] using (φ g).monotone ht.1,
        by simpa [mapLeaf, he] using (φ g).monotone ht.2⟩
    · right; right; left
      simpa [mapLeaf, he] using (φ g).monotone ht
    · right; right; right
      simpa [mapLeaf, he] using (φ g).monotone ht
  have hl : l ∈ S := ⟨1, by simp [mapLeaf]⟩
  obtain ⟨k, ⟨g, rfl⟩, hg⟩ := compactly_contains_leaf S
    (covering_of_minimal φ hdense S ⟨l, hl⟩ hinv) hcf l hl
  exact ⟨g, hg⟩

end LineLamination

namespace FreeCircleCoordinates

private lemma zpow_strictMono (f : ℝ ≃o ℝ) (hf : ∀ x : ℝ, x < f x) (p : ℝ) :
    StrictMono (fun n : ℤ => (f ^ n) p) := by
  apply strictMono_int_of_lt_succ
  intro n
  rw [zpow_add_one]
  exact (f ^ n).strictMono (hf p)

private lemma zpow_coinitial (f : ℝ ≃o ℝ) (hf : ∀ x : ℝ, x < f x) (p x : ℝ) :
    ∃ n : ℤ, (f ^ n) p < x := by
  obtain ⟨n, hn⟩ := LineAction.pow_cofinal f hf x p
  refine ⟨-(n : ℤ), ?_⟩
  have ht := (f ^ n)⁻¹.strictMono hn
  simpa only [zpow_neg, zpow_natCast, RelIso.inv_apply_self] using ht

private lemma zpow_cofinal (f : ℝ ≃o ℝ) (hf : ∀ x : ℝ, x < f x) (p x : ℝ) :
    ∃ n : ℤ, x < (f ^ n) p := by
  obtain ⟨n, hn⟩ := LineAction.pow_cofinal f hf p x
  exact ⟨n, by simpa using hn⟩

private lemma fundamental_domain (f : ℝ ≃o ℝ) (hf : ∀ x : ℝ, x < f x) (p x : ℝ) :
    ∃ n : ℤ, (f ^ n) p ≤ x ∧ x < (f ^ (n + 1)) p := by
  have hle : ∃ n : ℤ, (f ^ n) p ≤ x := by
    obtain ⟨n, hn⟩ := zpow_coinitial f hf p x
    exact ⟨n, hn.le⟩
  have hb : ∃ b : ℤ, ∀ n : ℤ, (f ^ n) p ≤ x → n ≤ b := by
    obtain ⟨b, hb⟩ := zpow_cofinal f hf p x
    refine ⟨b, fun n hn => ?_⟩
    exact ((zpow_strictMono f hf p).lt_iff_lt.mp (hn.trans_lt hb)).le
  obtain ⟨n, hn, hmax⟩ := Int.exists_greatest_of_bdd hb hle
  exact ⟨n, hn, lt_of_not_ge (fun h => (show n < n + 1 by omega).not_ge (hmax _ h))⟩

private noncomputable def coordinate (f : ℝ ≃o ℝ) (p : ℝ) (x : ℝ) : ℝ :=
  let n := sSup {n : ℤ | (f ^ n) p ≤ x}
  (n : ℝ) + ((f ^ (-n)) x - p) / (f p - p)

private lemma coordinate_on_strip (f : ℝ ≃o ℝ) (hf : ∀ x : ℝ, x < f x)
    (p x : ℝ) (n : ℤ) (hx : (f ^ n) p ≤ x) (hx' : x < (f ^ (n + 1)) p) :
    coordinate f p x = (n : ℝ) + ((f ^ (-n)) x - p) / (f p - p) := by
  have hs : sSup {k : ℤ | (f ^ k) p ≤ x} = n := by
    apply csSup_eq_of_forall_le_of_forall_lt_exists_gt
    · exact ⟨n, hx⟩
    · intro k hk
      exact Int.lt_add_one_iff.mp ((zpow_strictMono f hf p).lt_iff_lt.mp (hk.trans_lt hx'))
    · intro b hbn
      exact ⟨n, hx, hbn⟩
  simp only [coordinate, hs]

private lemma strip_normalized (f : ℝ ≃o ℝ) (_hf : ∀ x : ℝ, x < f x)
    (p x : ℝ) (n : ℤ) (hx : (f ^ n) p ≤ x) (hx' : x < (f ^ (n + 1)) p) :
    p ≤ (f ^ (-n)) x ∧ (f ^ (-n)) x < f p := by
  have h₀ := (f ^ (-n)).monotone hx
  have h₁ := (f ^ (-n)).strictMono hx'
  have he : f ^ (-n) * f ^ (n + 1) = f := by rw [← zpow_add]; simp
  constructor
  · simpa [zpow_neg] using h₀
  · have ht : (f ^ (-n)) ((f ^ (n + 1)) p) = f p := congrArg (fun f : ℝ ≃o ℝ => f p) he
    rwa [ht] at h₁

private lemma coordinate_mem_strip (f : ℝ ≃o ℝ) (hf : ∀ x : ℝ, x < f x)
    (p x : ℝ) (n : ℤ) (hx : (f ^ n) p ≤ x) (hx' : x < (f ^ (n + 1)) p) :
    (n : ℝ) ≤ coordinate f p x ∧ coordinate f p x < (n : ℝ) + 1 := by
  rw [coordinate_on_strip f hf p x n hx hx']
  have ht := strip_normalized f hf p x n hx hx'
  constructor
  · exact le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr ht.1) (sub_pos.mpr (hf p)).le)
  · have hfrac : ((f ^ (-n)) x - p) / (f p - p) < 1 :=
      (div_lt_one (sub_pos.mpr (hf p))).mpr (sub_lt_sub_right ht.2 p)
    linarith

private lemma coordinate_strictMono (f : ℝ ≃o ℝ) (hf : ∀ x : ℝ, x < f x) (p : ℝ) :
    StrictMono (coordinate f p) := by
  intro x y hxy
  obtain ⟨n, hnx, hxn⟩ := fundamental_domain f hf p x
  obtain ⟨m, hmy, hym⟩ := fundamental_domain f hf p y
  have hnm : n ≤ m := Int.lt_add_one_iff.mp ((zpow_strictMono f hf p).lt_iff_lt.mp
    (hnx.trans_lt (hxy.trans hym)))
  rcases eq_or_lt_of_le hnm with he | hlt
  · subst m
    rw [coordinate_on_strip f hf p x n hnx hxn, coordinate_on_strip f hf p y n hmy hym]
    exact add_lt_add_right (div_lt_div_of_pos_right
      (sub_lt_sub_right ((f ^ (-n)).strictMono hxy) p) (sub_pos.mpr (hf p))) _
  · have hxI := coordinate_mem_strip f hf p x n hnx hxn
    have hyI := coordinate_mem_strip f hf p y m hmy hym
    have hcast : (n : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hlt
    exact hxI.2.trans_le (hcast.trans hyI.1)

private lemma coordinate_surjective (f : ℝ ≃o ℝ) (hf : ∀ x : ℝ, x < f x) (p : ℝ) :
    Function.Surjective (coordinate f p) := by
  intro t
  let n := Int.floor t
  let x := p + (t - (n : ℝ)) * (f p - p)
  have hden : 0 < f p - p := sub_pos.mpr (hf p)
  have hx₀ : p ≤ x := by
    apply le_add_of_nonneg_right
    exact mul_nonneg (sub_nonneg.mpr (Int.floor_le t)) hden.le
  have hx₁ : x < f p := by
    have ht := Int.lt_floor_add_one t
    have hfrac : t - (n : ℝ) < 1 := by dsimp only [n]; linarith
    have ht' := mul_lt_mul_of_pos_right hfrac hden
    dsimp only [x]
    linarith
  have hstrip₀ : (f ^ n) p ≤ (f ^ n) x := (f ^ n).monotone hx₀
  have hstrip₁ : (f ^ n) x < (f ^ (n + 1)) p := by
    rw [zpow_add_one]
    exact (f ^ n).strictMono hx₁
  refine ⟨(f ^ n) x, ?_⟩
  rw [coordinate_on_strip f hf p _ n hstrip₀ hstrip₁]
  simp only [zpow_neg, RelIso.inv_apply_self]
  dsimp [x]
  field_simp
  ring

private noncomputable def conjugacy (f : ℝ ≃o ℝ) (hf : ∀ x : ℝ, x < f x) (p : ℝ) : ℝ ≃o ℝ :=
  (coordinate_strictMono f hf p).orderIsoOfSurjective (coordinate f p) (coordinate_surjective f hf p)

private lemma coordinate_equivariant (f : ℝ ≃o ℝ) (hf : ∀ x : ℝ, x < f x) (p x : ℝ) :
    coordinate f p (f x) = coordinate f p x + 1 := by
  obtain ⟨n, hnx, hxn⟩ := fundamental_domain f hf p x
  have hstrip₀ : (f ^ (n + 1)) p ≤ f x := by
    have ht := f.monotone hnx
    have he : f * f ^ n = f ^ (n + 1) := by
      rw [zpow_add_one]
      exact (Commute.self_zpow f n).eq
    rwa [← RelIso.mul_apply, he] at ht
  have hstrip₁ : f x < (f ^ ((n + 1) + 1)) p := by
    have ht := f.strictMono hxn
    have he : f * f ^ (n + 1) = f ^ ((n + 1) + 1) := by
      rw [zpow_add_one f (n + 1)]
      exact (Commute.self_zpow f (n + 1)).eq
    rwa [← RelIso.mul_apply, he] at ht
  rw [coordinate_on_strip f hf p (f x) (n + 1) hstrip₀ hstrip₁,
    coordinate_on_strip f hf p x n hnx hxn]
  have he : f ^ (-(n + 1)) * f = f ^ (-n) := by
    rw [← zpow_add_one]
    congr 1
    omega
  have hx : (f ^ (-(n + 1))) (f x) = (f ^ (-n)) x := congrArg (fun f : ℝ ≃o ℝ => f x) he
  rw [hx, Int.cast_add, Int.cast_one]
  ring

private lemma central_semiconjugacy {G : Type*} [Group G]
    (hvirt : ∃ N : Subgroup G, N.Normal ∧ N.FiniteIndex ∧ Group.IsSolvable N)
    (φ : G →* (ℝ ≃o ℝ)) (a : G) (ha : ∀ x : ℝ, x < φ a x)
    (hcomm : ∀ g : G, Commute (φ g) (φ a)) :
    ∃ ψ : G →* (ℝ ≃o ℝ), (∀ g : G, ∃ b : ℝ, ∀ x : ℝ, ψ g x = x + b) ∧
      (∀ x : ℝ, ∃ g : G, ψ g x ≠ x) ∧
      ∃ H : ℝ → ℝ, Monotone H ∧ ∀ (g : G) (x : ℝ), H (φ g x) = ψ g (H x) := by
  let e := conjugacy (φ a) ha 0
  have he (x : ℝ) : e (φ a x) = e x + 1 := coordinate_equivariant (φ a) ha 0 x
  let ρ := (IntervalCoordinates.conjugate e).comp φ
  have hρa (x : ℝ) : ρ a x = x + 1 := by
    change e (φ a (e.symm x)) = x + 1
    rw [he, e.apply_symm_apply]
  have hρ (g : G) (x : ℝ) : ρ g (x + 1) = ρ g x + 1 := by
    have h := congrArg (fun f : ℝ ≃o ℝ => f x)
      (show ρ g * ρ a = ρ a * ρ g from (hcomm g).map (IntervalCoordinates.conjugate e))
    simpa only [RelIso.coe_mul, Function.comp_apply, hρa] using h
  let F : G →* CircleDeg1Lift :=
    { toFun g := ⟨⟨ρ g, (ρ g).monotone⟩, hρ g⟩
      map_one' := by ext x; exact congrArg (fun f : ℝ ≃o ℝ => f x) ρ.map_one
      map_mul' g k := by ext x; exact congrArg (fun f : ℝ ≃o ℝ => f x) (ρ.map_mul g k) }
  obtain ⟨h, hh⟩ := SolvableTranslationNumber.virtual_circle_semiconjugacy hvirt F.toHomUnits
  let τ : G →* Multiplicative ℝ :=
    { toFun g := Multiplicative.ofAdd (F g).translationNumber
      map_one' := by simp
      map_mul' g k := by
        obtain ⟨N, _, hNfin, hNsol⟩ := hvirt
        let : N.FiniteIndex := hNfin
        let : Group.IsSolvable N := hNsol
        exact SolvableTranslationNumber.virtual_transnum_additive N F.toHomUnits g k }
  let ψ := LineAction.translationAction τ
  have hτa : (τ a).toAdd = 1 := by
    change (F a).translationNumber = 1
    simpa using CircleDeg1Lift.translationNumber_of_eq_add_int (f := F a) (x := 0)
      (m := 1) (by change ρ a 0 = 0 + (1 : ℤ); simpa using hρa 0)
  refine ⟨ψ, fun g => ⟨(τ g).toAdd, fun _ => rfl⟩, ?_, fun x => h (e x),
    h.monotone.comp e.monotone, ?_⟩
  · intro x
    refine ⟨a, ?_⟩
    change x + (τ a).toAdd ≠ x
    rw [hτa]
    exact (lt_add_one x).ne'
  · intro g x
    have ht := hh g (e x)
    have hρgx : (F.toHomUnits g : CircleDeg1Lift) (e x) = e (φ g x) := by
      change e (φ g (e.symm (e x))) = e (φ g x)
      rw [e.symm_apply_apply]
    rw [hρgx] at ht
    exact ht

end FreeCircleCoordinates

namespace MonotoneFibers

private noncomputable def rightInverse (H : ℝ → ℝ) (x : ℝ) : ℝ := sSup {y : ℝ | H y ≤ x}

private lemma bdd (H : ℝ → ℝ) (hm : Monotone H) (hs : Function.Surjective H) (x : ℝ) :
    BddAbove {y : ℝ | H y ≤ x} := by
  obtain ⟨z, hz⟩ := hs (x + 1)
  refine ⟨z, fun y hy => ?_⟩
  change H y ≤ x at hy
  apply le_of_not_gt
  intro hzy
  have ht := hm hzy.le
  rw [hz] at ht
  linarith

private lemma nonempty (H : ℝ → ℝ) (hs : Function.Surjective H) (x : ℝ) :
    {y : ℝ | H y ≤ x}.Nonempty := by
  obtain ⟨z, rfl⟩ := hs x
  exact ⟨z, show H z ≤ H z from le_rfl⟩

private lemma rightInverse_spec (H : ℝ → ℝ) (hm : Monotone H) (hs : Function.Surjective H) :
    Function.RightInverse (rightInverse H) H := by
  intro x
  have hc : IsClosed {y : ℝ | H y ≤ x} :=
    isClosed_le (hm.continuous_of_surjective hs) continuous_const
  have hx : H (rightInverse H x) ≤ x := hc.csSup_mem (nonempty H hs x) (bdd H hm hs x)
  obtain ⟨y, hy⟩ := hs x
  have hle : y ≤ rightInverse H x := le_csSup (bdd H hm hs x) (show H y ≤ x from hy.le)
  have ht := hm hle
  rw [hy] at ht
  exact le_antisymm hx ht

private lemma rightInverse_strictMono (H : ℝ → ℝ) (hm : Monotone H) (hs : Function.Surjective H) :
    StrictMono (rightInverse H) := by
  intro x y hxy
  apply hm.reflect_lt
  rwa [rightInverse_spec H hm hs, rightInverse_spec H hm hs]

private noncomputable def embedding (H : ℝ → ℝ) (hm : Monotone H) (hs : Function.Surjective H) : ℝ ↪o ℝ :=
  OrderEmbedding.ofStrictMono (rightInverse H) (rightInverse_strictMono H hm hs)

private lemma equivariant {G : Type*} [Group G] (φ ψ : G →* (ℝ ≃o ℝ))
    (H : ℝ → ℝ) (hm : Monotone H) (hs : Function.Surjective H)
    (he : ∀ (g : G) (x : ℝ), H (φ g x) = ψ g (H x)) :
    ∀ (g : G) (x : ℝ), φ g (rightInverse H x) = rightInverse H (ψ g x) := by
  have hadj : IsOrderRightAdjoint H (rightInverse H) :=
    isOrderRightAdjoint_csSup H (fun x => nonempty H hs x) (bdd H hm hs)
  intro g x
  have hsem : Function.Semiconj H (φ g) (ψ g).toOrderEmbedding := he g
  exact (hsem.symm_adjoint hadj x).symm

end MonotoneFibers

namespace NormalTranslation

private lemma cyclic_normal_central {G : Type*} [Group G] (φ : G →* (ℝ ≃o ℝ))
    (A : Subgroup G) [A.Normal]
    (hfree : ∀ a : A, (∃ x : ℝ, φ a x = x) → a = 1)
    (τ : A →* Multiplicative ℝ) (hτi : Function.Injective τ)
    (horder : ∀ a b : A, (τ a).toAdd ≤ (τ b).toAdd ↔ φ a 0 ≤ φ b 0)
    (hleast : ∃ u : A, 0 < (τ u).toAdd ∧ ∀ v : A, 0 < (τ v).toAdd → (τ u).toAdd ≤ (τ v).toAdd) :
    ∃ u : A, (∀ x : ℝ, x < φ u x) ∧ ∀ g : G, Commute (φ g) (φ u) := by
  obtain ⟨u, hu, hmin⟩ := hleast
  let ρ := φ.comp A.subtype
  have hpos (a : A) : 0 < (τ a).toAdd ↔ 0 < φ a 0 := by
    have ht := not_congr (horder a 1)
    simpa using ht
  have huφ := (hpos u).mp hu
  refine ⟨u, LineAction.free_sign_uniform ρ hfree u 0 huφ, fun g => ?_⟩
  let e := MulAut.conjNormal (H := A) g
  have order_conj : ∀ a b : A, (τ a).toAdd ≤ (τ b).toAdd ↔ (τ (e a)).toAdd ≤ (τ (e b)).toAdd := by
    intro a b
    rw [horder, horder]
    change φ a 0 ≤ φ b 0 ↔ φ (g * (a : G) * g⁻¹) 0 ≤ φ (g * (b : G) * g⁻¹) 0
    simp only [map_mul, map_inv, RelIso.coe_mul, Function.comp_apply, (φ g).le_iff_le]
    exact ⟨LineAction.free_compare ρ hfree a b 0 ((φ g)⁻¹ 0),
      LineAction.free_compare ρ hfree a b ((φ g)⁻¹ 0) 0⟩
  have pos_conj (a : A) : 0 < (τ a).toAdd ↔ 0 < (τ (e a)).toAdd := by
    have ht := not_congr (order_conj a 1)
    simpa using ht
  have h₁ : (τ u).toAdd ≤ (τ (e u)).toAdd := hmin (e u) ((pos_conj u).mp hu)
  have h₂ : (τ (e u)).toAdd ≤ (τ u).toAdd := by
    have hpu : 0 < (τ (e.symm u)).toAdd := (pos_conj (e.symm u)).mpr (by simpa using hu)
    have ht := (order_conj u (e.symm u)).mp (hmin _ hpu)
    simpa using ht
  have he : e u = u := hτi (show τ (e u) = τ u from le_antisymm h₂ h₁)
  have hcoe : g * (u : G) * g⁻¹ = (u : G) := congrArg Subtype.val he
  have hgu : g * (u : G) = (u : G) * g := by
    have ht := congrArg (· * g) hcoe
    simpa [mul_assoc] using ht
  change φ g * φ u = φ u * φ g
  rw [← map_mul, hgu, map_mul]

private lemma free_normal_affine {G : Type*} [Group G]
    (hvirt : ∃ N : Subgroup G, N.Normal ∧ N.FiniteIndex ∧ Group.IsSolvable N)
    (φ : G →* (ℝ ≃o ℝ)) (A : Subgroup G) [A.Normal]
    (hcomm : ∀ a b : A, a * b = b * a)
    (hfree : ∀ a : A, (∃ x : ℝ, φ a x = x) → a = 1)
    (hirr : ∀ x : ℝ, ∃ a : A, φ a x ≠ x) :
    ∃ ψ : G →* (ℝ ≃o ℝ), (∀ g : G, AffineAction.IsAffine (ψ g)) ∧
      (∀ x : ℝ, ∃ g : G, ψ g x ≠ x) ∧
      ∃ H : ℝ → ℝ, Monotone H ∧ ∀ (g : G) (x : ℝ), H (φ g x) = ψ g (H x) := by
  let ρ := φ.comp A.subtype
  let _ : CommGroup A := { (inferInstance : Group A) with mul_comm := hcomm }
  obtain ⟨τ, hτi, hτo⟩ := LineAction.free_abelian_translation_coordinate ρ hfree
  let T : AddSubgroup ℝ :=
    { carrier := Set.range (fun a : A => (τ a).toAdd)
      zero_mem' := ⟨1, by simp⟩
      add_mem' := by rintro x y ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a * b, by simp⟩
      neg_mem' := by rintro x ⟨a, rfl⟩; exact ⟨a⁻¹, by simp⟩ }
  by_cases hTd : Dense (T : Set ℝ)
  · obtain ⟨ψ, hAff, hIrr, H, hHm, _, hHe⟩ := free_normal_dense_affine φ A hfree hirr τ hτi hτo hTd
    exact ⟨ψ, hAff, hIrr, H, hHm, hHe⟩
  · have hTbot : T ≠ ⊥ := by
      intro ht
      obtain ⟨a, ha⟩ := hirr 0
      have ht₀ : (τ a).toAdd = 0 := by
        have hh : (τ a).toAdd ∈ T := ⟨a, rfl⟩
        simpa [ht] using hh
      have he : a = 1 := hτi (show τ a = τ 1 from by simpa using ht₀)
      exact ha (by rw [he]; simp)
    have hex : ∃ ε : ℝ, 0 < ε ∧ Disjoint (T : Set ℝ) (Set.Ioo 0 ε) := by
      by_contra hn
      apply hTd
      apply AddSubgroup.dense_of_not_isolated_zero
      intro ε hε
      have hnd : ¬ Disjoint (T : Set ℝ) (Set.Ioo 0 ε) := fun h => hn ⟨ε, hε, h⟩
      obtain ⟨x, hxT, hxI⟩ := Set.not_disjoint_iff.mp hnd
      exact ⟨x, hxT, hxI⟩
    obtain ⟨ε, hε, hεT⟩ := hex
    obtain ⟨t, ⟨htT, htpos⟩, htmin⟩ := AddSubgroup.exists_isLeast_pos hTbot hε hεT
    obtain ⟨u, rfl⟩ := htT
    have hleast : ∃ u : A, 0 < (τ u).toAdd ∧
        ∀ v : A, 0 < (τ v).toAdd → (τ u).toAdd ≤ (τ v).toAdd :=
      ⟨u, htpos, fun v hv => htmin ⟨⟨v, rfl⟩, hv⟩⟩
    obtain ⟨u, hu, huc⟩ := cyclic_normal_central φ A hfree τ hτi hτo hleast
    obtain ⟨ψ, hψ, hIrr, H, hHm, hHe⟩ :=
      FreeCircleCoordinates.central_semiconjugacy hvirt φ (u : G) hu huc
    refine ⟨ψ, ?_, hIrr, H, hHm, hHe⟩
    intro g
    obtain ⟨b, hb⟩ := hψ g
    exact ⟨1, b, zero_lt_one, fun x => by simpa using hb x⟩

end NormalTranslation

namespace PositivePart

private noncomputable def ofIso {α : Type*} [LinearOrder α] (f : α ≃o α) : α ≃o α where
  toFun x := max x (f x)
  invFun x := min x (f⁻¹ x)
  left_inv x := by
    change min (max x (f x)) (f⁻¹ (max x (f x))) = x
    by_cases hx : x ≤ f x
    · rw [max_eq_right hx, RelIso.inv_apply_self, min_eq_right hx]
    · have hfx : f x ≤ x := le_of_not_ge hx
      have hi : x ≤ f⁻¹ x := by
        have ht := f⁻¹.monotone hfx
        simpa using ht
      rw [max_eq_left hfx, min_eq_left hi]
  right_inv x := by
    change max (min x (f⁻¹ x)) (f (min x (f⁻¹ x))) = x
    by_cases hx : x ≤ f⁻¹ x
    · have hfx : f x ≤ x := by
        have ht := f.monotone hx
        simpa using ht
      rw [min_eq_left hx, max_eq_left hfx]
    · have hi : f⁻¹ x ≤ x := le_of_not_ge hx
      rw [min_eq_right hi, RelIso.apply_inv_self, max_eq_right hi]
  map_rel_iff' := by
    intro x y
    change max x (f x) ≤ max y (f y) ↔ x ≤ y
    constructor
    · intro h
      by_contra hn
      have hxy : y < x := lt_of_not_ge hn
      have ht : max y (f y) < max x (f x) :=
        max_lt (hxy.trans_le (le_max_left _ _)) ((f.strictMono hxy).trans_le (le_max_right _ _))
      exact ht.not_ge h
    · intro h
      exact max_le_max h (f.monotone h)

private lemma apply {α : Type*} [LinearOrder α] (f : α ≃o α) (x : α) :
    ofIso f x = max x (f x) := rfl

private lemma le_apply {α : Type*} [LinearOrder α] (f : α ≃o α) (x : α) : x ≤ ofIso f x :=
  le_max_left _ _

private lemma fixed {α : Type*} [LinearOrder α] (f : α ≃o α) {x : α} (hx : f x = x) :
    ofIso f x = x := by simp [apply, hx]

private lemma commute {α : Type*} [LinearOrder α] (f k : α ≃o α) (hc : Commute k f) :
    Commute k (ofIso f) := by
  ext x
  change k (max x (f x)) = max (k x) (f (k x))
  rw [k.monotone.map_max]
  exact congrArg (max (k x)) (congrArg (fun f : α ≃o α => f x) hc)

private lemma equivariant {α β : Type*} [LinearOrder α] [LinearOrder β]
    (i : α ↪o β) (f : α ≃o α) (k : β ≃o β) (hi : ∀ x, k (i x) = i (f x)) :
    ∀ x, ofIso k (i x) = i (ofIso f x) := by
  intro x
  simp only [apply, hi, i.monotone.map_max]

private lemma lower_bound (f : ClosedUnitInterval ≃o ClosedUnitInterval)
    (c : ℝ) (hc : c ≤ 1) (p R : ClosedUnitInterval)
    (hf : ∀ x y : ClosedUnitInterval, p ≤ x → x ≤ y → y ≤ R →
      c * ((y : ℝ) - x) ≤ (f y : ℝ) - f x) :
    ∀ x y : ClosedUnitInterval, p ≤ x → x ≤ y → y ≤ R →
      c * ((y : ℝ) - x) ≤ (ofIso f y : ℝ) - ofIso f x := by
  intro x y hpx hxy hyR
  have hd : 0 ≤ (y : ℝ) - x := sub_nonneg.mpr hxy
  have h₁ := hf x y hpx hxy hyR
  have h₂ : c * ((y : ℝ) - x) ≤ (y : ℝ) - x := by
    exact (mul_le_mul_of_nonneg_right hc hd).trans_eq (one_mul _)
  change c * ((y : ℝ) - x) ≤ (max (y : ℝ) (f y)) - max (x : ℝ) (f x)
  rcases le_total (f x : ℝ) x with hx | hx
  · rw [max_eq_left hx]
    exact h₂.trans (sub_le_sub_right (le_max_left _ _) _)
  · rw [max_eq_right hx]
    exact h₁.trans (sub_le_sub_right (le_max_right _ _) _)

end PositivePart

namespace PackingWords

private def Digits (N : ℕ) : ℕ → Type
  | 0 => PUnit
  | n + 1 => Fin N × Digits N n

private instance digitsFintype (N : ℕ) : (n : ℕ) → Fintype (Digits N n)
  | 0 => inferInstanceAs (Fintype PUnit)
  | n + 1 => @instFintypeProd (Fin N) (Digits N n) inferInstance (digitsFintype N n)

private lemma card_digits (N n : ℕ) : Fintype.card (Digits N n) = N ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Fintype.card (Fin N × Digits N n) = N ^ (n + 1)
    rw [Fintype.card_prod, Fintype.card_fin, ih, pow_succ']

private def word {M : Type*} [Group M] (f k : M) (N : ℕ) : (n : ℕ) → Digits N n → M
  | 0, _ => 1
  | n + 1, w => k ^ w.1.val * f⁻¹ * word f k N n w.2 * f

private lemma word_above {α : Type*} [LinearOrder α] (f k : α ≃o α)
    (hk : ∀ x, x ≤ k x) (N n : ℕ) (w : Digits N n) (x : α) :
    x ≤ word f k N n w x := by
  have hpow (m : ℕ) (x : α) : x ≤ (k ^ m) x := by
    induction m with
    | zero => exact le_rfl
    | succ m ih => rw [pow_succ']; exact (hk x).trans (k.monotone ih)
  induction n generalizing x with
  | zero => exact le_rfl
  | succ n ih =>
    rcases w with ⟨d, w⟩
    have h₁ : f x ≤ word f k N n w (f x) := ih w (f x)
    have ht := f⁻¹.monotone h₁
    rw [RelIso.inv_apply_self] at ht
    exact ht.trans (hpow d.val (f⁻¹ (word f k N n w (f x))))

private lemma word_fixed {α : Type*} [LinearOrder α] (f k : α ≃o α)
    (R : α) (hf : f R = R) (hk : k R = R) (N n : ℕ) (w : Digits N n) :
    word f k N n w R = R := by
  have hkp (m : ℕ) : (k ^ m) R = R := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [pow_succ']
      change k ((k ^ m) R) = R
      rw [ih, hk]
  have hi : f⁻¹ R = R := by
    apply f.injective
    rw [RelIso.apply_inv_self, hf]
  induction n with
  | zero => rfl
  | succ n ih =>
    rcases w with ⟨d, w⟩
    simp only [word, RelIso.coe_mul, Function.comp_apply, hf, ih, hkp, hi]

private lemma word_equivariant {α β : Type*} [LinearOrder α] [LinearOrder β]
    (i : α ↪o β) (f k : α ≃o α) (F K : β ≃o β)
    (hf : ∀ x, F (i x) = i (f x)) (hk : ∀ x, K (i x) = i (k x)) :
    ∀ N n (w : Digits N n) x, word F K N n w (i x) = i (word f k N n w x) := by
  have hi : ∀ x, F⁻¹ (i x) = i (f⁻¹ x) := by
    intro x
    apply F.injective
    rw [RelIso.apply_inv_self, hf, RelIso.apply_inv_self]
  have hp : ∀ m x, (K ^ m) (i x) = i ((k ^ m) x) := by
    intro m x
    induction m generalizing x with
    | zero => rfl
    | succ m ih =>
      rw [pow_succ', pow_succ']
      change K ((K ^ m) (i x)) = i (k ((k ^ m) x))
      rw [ih, hk]
  intro N n
  induction n with
  | zero => exact fun _ _ => rfl
  | succ n ih =>
    rintro ⟨d, w⟩ x
    simp only [word, RelIso.coe_mul, Function.comp_apply, hf, ih, hp, hi]

private lemma power_lower_bound (k : ClosedUnitInterval ≃o ClosedUnitInterval)
    (p R : ClosedUnitInterval) (hk : ∀ x, x ≤ k x) (hkR : k R = R)
    (d : ℝ) (hd : 0 ≤ d)
    (hbound : ∀ x y : ClosedUnitInterval, p ≤ x → x ≤ y → y ≤ R →
      d * ((y : ℝ) - x) ≤ (k y : ℝ) - k x)
    (n : ℕ) (x y : ClosedUnitInterval) (hpx : p ≤ x) (hxy : x ≤ y) (hyR : y ≤ R) :
    d ^ n * ((y : ℝ) - x) ≤ ((k ^ n) y : ℝ) - (k ^ n) x := by
  induction n generalizing x y with
  | zero => simp
  | succ n ih =>
    have hpx' : p ≤ k x := hpx.trans (hk x)
    have hyR' : k y ≤ R := (k.monotone hyR).trans_eq hkR
    calc
      d ^ (n + 1) * ((y : ℝ) - x) = d ^ n * (d * ((y : ℝ) - x)) := by rw [pow_succ]; ring
      _ ≤ d ^ n * ((k y : ℝ) - k x) :=
        mul_le_mul_of_nonneg_left (hbound x y hpx hxy hyR) (pow_nonneg hd n)
      _ ≤ ((k ^ n) (k y) : ℝ) - (k ^ n) (k x) := ih _ _ hpx' (k.monotone hxy) hyR'
      _ = ((k ^ (n + 1)) y : ℝ) - (k ^ (n + 1)) x := by rw [pow_succ]; rfl

private lemma recursive_lower_bound (f k : ClosedUnitInterval ≃o ClosedUnitInterval)
    (p R : ClosedUnitInterval) (_hpR : p ≤ R)
    (hf : ∀ x, p ≤ x → x ≤ R → x ≤ f x) (hfR : f R = R)
    (hk : ∀ x, x ≤ k x) (hkR : k R = R)
    (c d e : ℝ) (hc : 0 ≤ c) (hd : 0 ≤ d) (hd₁ : d ≤ 1) (he : 0 ≤ e)
    (hcf : ∀ x y : ClosedUnitInterval, p ≤ x → x ≤ y → y ≤ R →
      c * ((y : ℝ) - x) ≤ (f y : ℝ) - f x)
    (hdk : ∀ x y : ClosedUnitInterval, p ≤ x → x ≤ y → y ≤ R →
      d * ((y : ℝ) - x) ≤ (k y : ℝ) - k x)
    (hef : ∀ x y : ClosedUnitInterval, p ≤ x → x ≤ y → y ≤ R →
      e * ((y : ℝ) - x) ≤ (f⁻¹ y : ℝ) - f⁻¹ x)
    (N n : ℕ) (w : Digits N n)
    (x y : ClosedUnitInterval) (hpx : p ≤ x) (hxy : x ≤ y) (hyR : y ≤ R) :
    (c * d ^ N * e) ^ n * ((y : ℝ) - x) ≤
      (word f k N n w y : ℝ) - word f k N n w x := by
  have hiR : f⁻¹ R = R := by apply f.injective; rw [RelIso.apply_inv_self, hfR]
  have hbase : 0 ≤ c * d ^ N * e := mul_nonneg (mul_nonneg hc (pow_nonneg hd N)) he
  induction n generalizing x y with
  | zero => simp [word]
  | succ n ih =>
    rcases w with ⟨a, w⟩
    let X := word f k N n w (f x)
    let Y := word f k N n w (f y)
    have hpxf : p ≤ f x := hpx.trans (hf x hpx (hxy.trans hyR))
    have hfyR : f y ≤ R := (f.monotone hyR).trans_eq hfR
    have hXY : X ≤ Y := (word f k N n w).monotone (f.monotone hxy)
    have hpX : p ≤ X := hpxf.trans (word_above f k hk N n w (f x))
    have hYR : Y ≤ R :=
      ((word f k N n w).monotone hfyR).trans_eq (word_fixed f k R hfR hkR N n w)
    have hpXi : p ≤ f⁻¹ X := by
      have ht := f⁻¹.monotone (word_above f k hk N n w (f x))
      rw [RelIso.inv_apply_self] at ht
      exact hpx.trans ht
    have hYiR : f⁻¹ Y ≤ R := (f⁻¹.monotone hYR).trans_eq hiR
    have hpower := power_lower_bound k p R hk hkR d hd hdk a.val (f⁻¹ X) (f⁻¹ Y)
      hpXi (f⁻¹.monotone hXY) hYiR
    have hpow : d ^ N ≤ d ^ a.val := pow_le_pow_of_le_one hd hd₁ a.isLt.le
    have hstep₁ := hcf x y hpx hxy hyR
    have hstep₂ := ih w (f x) (f y) hpxf (f.monotone hxy) hfyR
    have hstep₃ := hef X Y hpX hXY hYR
    calc
      (c * d ^ N * e) ^ (n + 1) * ((y : ℝ) - x) =
          d ^ N * (e * ((c * d ^ N * e) ^ n * (c * ((y : ℝ) - x)))) := by
        rw [pow_succ]; ring
      _ ≤ d ^ N * (e * ((c * d ^ N * e) ^ n * ((f y : ℝ) - f x))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hstep₁ (pow_nonneg hbase n)) he) (pow_nonneg hd N)
      _ ≤ d ^ N * (e * ((Y : ℝ) - X)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hstep₂ he) (pow_nonneg hd N)
      _ ≤ d ^ N * ((f⁻¹ Y : ℝ) - f⁻¹ X) :=
        mul_le_mul_of_nonneg_left hstep₃ (pow_nonneg hd N)
      _ ≤ d ^ a.val * ((f⁻¹ Y : ℝ) - f⁻¹ X) :=
        mul_le_mul_of_nonneg_right hpow (sub_nonneg.mpr (f⁻¹.monotone hXY))
      _ ≤ ((k ^ a.val) (f⁻¹ Y) : ℝ) - (k ^ a.val) (f⁻¹ X) := hpower
      _ = (word f k N (n + 1) (a, w) y : ℝ) - word f k N (n + 1) (a, w) x := rfl

private lemma support_packing (f k : ℝ ≃o ℝ) (l r : ℝ) (_hlr : l < r)
    (hk : ∀ x : ℝ, x ≤ k x) (hkl : k l = l) (hkr : k r = r)
    (hfl : l < f⁻¹ l) (hfr : f⁻¹ r < r)
    (hsep : f⁻¹ r ≤ k (f⁻¹ l)) :
    ∀ N n,
      (∀ w : Digits N n, l ≤ word f k N n w ((f⁻¹ ^ n) l) ∧
        word f k N n w ((f⁻¹ ^ n) r) ≤ r) ∧
      Pairwise (fun u v : Digits N n =>
        Disjoint (Set.Ioo (word f k N n u ((f⁻¹ ^ n) l)) (word f k N n u ((f⁻¹ ^ n) r)))
          (Set.Ioo (word f k N n v ((f⁻¹ ^ n) l)) (word f k N n v ((f⁻¹ ^ n) r)))) := by
  have hklp (m : ℕ) : (k ^ m) l = l := by
    induction m with
    | zero => rfl
    | succ m ih => rw [pow_succ']; change k ((k ^ m) l) = l; rw [ih, hkl]
  have hkrp (m : ℕ) : (k ^ m) r = r := by
    induction m with
    | zero => rfl
    | succ m ih => rw [pow_succ']; change k ((k ^ m) r) = r; rw [ih, hkr]
  have hpowmono (x : ℝ) : Monotone (fun n : ℕ => (k ^ n) x) := by
    apply monotone_nat_of_le_succ
    intro n
    rw [pow_succ']
    exact hk _
  intro N n
  induction n with
  | zero =>
    refine ⟨fun _ => ⟨le_rfl, le_rfl⟩, ?_⟩
    change Pairwise (fun u v : PUnit => _)
    intro u v huv
    exact False.elim (huv (Subsingleton.elim u v))
  | succ n ih =>
    have he (x : ℝ) : f ((f⁻¹ ^ (n + 1)) x) = (f⁻¹ ^ n) x := by rw [pow_succ']; simp
    have hb (w : Digits N n) : f⁻¹ l ≤ f⁻¹ (word f k N n w ((f⁻¹ ^ n) l)) ∧
        f⁻¹ (word f k N n w ((f⁻¹ ^ n) r)) ≤ f⁻¹ r :=
      ⟨f⁻¹.monotone (ih.1 w).1, f⁻¹.monotone (ih.1 w).2⟩
    constructor
    · rintro ⟨d, w⟩
      simp only [word, RelIso.coe_mul, Function.comp_apply, he]
      exact ⟨(hklp d.val).symm.trans_le ((k ^ d.val).monotone (hfl.le.trans (hb w).1)),
        ((k ^ d.val).monotone ((hb w).2.trans hfr.le)).trans_eq (hkrp d.val)⟩
    · rintro ⟨d, u⟩ ⟨e, v⟩ hne
      simp only [word, RelIso.coe_mul, Function.comp_apply, he]
      rcases lt_trichotomy d.val e.val with hlt | heq | hgt
      · apply Set.disjoint_left.mpr
        intro x hxu hxv
        have h₁ := (k ^ d.val).monotone (hb u).2
        have h₂ := (k ^ e.val).monotone (hb v).1
        have hs : (k ^ d.val) (f⁻¹ r) ≤ (k ^ e.val) (f⁻¹ l) := by
          have ht := (k ^ d.val).monotone hsep
          have hp : (k ^ d.val) (k (f⁻¹ l)) = (k ^ (d.val + 1)) (f⁻¹ l) := by rw [pow_succ]; rfl
          rw [hp] at ht
          exact ht.trans (hpowmono _ (Nat.succ_le_of_lt hlt))
        exact (hxu.2.trans_le (h₁.trans (hs.trans h₂))).not_ge hxv.1.le
      · have hde : d = e := Fin.ext heq
        subst e
        have huv : u ≠ v := fun h => hne (congrArg (fun w => (d, w)) h)
        apply Set.disjoint_left.mpr
        intro x hx₁ hx₂
        have h₁ : f ((k ^ d.val)⁻¹ x) ∈
            Set.Ioo (word f k N n u ((f⁻¹ ^ n) l)) (word f k N n u ((f⁻¹ ^ n) r)) := by
          constructor
          · have ht := ((k ^ d.val)⁻¹).strictMono hx₁.1
            simp only [RelIso.inv_apply_self] at ht
            have hh := f.strictMono ht
            simpa using hh
          · have ht := ((k ^ d.val)⁻¹).strictMono hx₁.2
            simp only [RelIso.inv_apply_self] at ht
            have hh := f.strictMono ht
            simpa using hh
        have h₂ : f ((k ^ d.val)⁻¹ x) ∈
            Set.Ioo (word f k N n v ((f⁻¹ ^ n) l)) (word f k N n v ((f⁻¹ ^ n) r)) := by
          constructor
          · have ht := ((k ^ d.val)⁻¹).strictMono hx₂.1
            simp only [RelIso.inv_apply_self] at ht
            have hh := f.strictMono ht
            simpa using hh
          · have ht := ((k ^ d.val)⁻¹).strictMono hx₂.2
            simp only [RelIso.inv_apply_self] at ht
            have hh := f.strictMono ht
            simpa using hh
        exact Set.disjoint_left.mp (ih.2 huv) h₁ h₂
      · apply Set.disjoint_left.mpr
        intro x hxu hxv
        have h₁ := (k ^ e.val).monotone (hb v).2
        have h₂ := (k ^ d.val).monotone (hb u).1
        have hs : (k ^ e.val) (f⁻¹ r) ≤ (k ^ d.val) (f⁻¹ l) := by
          have ht := (k ^ e.val).monotone hsep
          have hp : (k ^ e.val) (k (f⁻¹ l)) = (k ^ (e.val + 1)) (f⁻¹ l) := by rw [pow_succ]; rfl
          rw [hp] at ht
          exact ht.trans (hpowmono _ (Nat.succ_le_of_lt hgt))
        exact (hxv.2.trans_le (h₁.trans (hs.trans h₂))).not_ge hxu.1.le

private lemma commute_word_of {α : Type*} [LinearOrder α] (f k a : α ≃o α)
    (hcomm : ∀ j : ℕ, Commute a (f⁻¹ ^ j * k * f ^ j)) :
    ∀ N n (w : Digits N n), Commute a (word f k N n w) := by
  have hc : ∀ j N n (w : Digits N n),
      Commute a (f⁻¹ ^ j * word f k N n w * f ^ j) := by
    intro j N n
    induction n generalizing j with
    | zero => intro w; simp [word]
    | succ n ih =>
      rintro ⟨d, w⟩
      have he : f⁻¹ ^ j * word f k N (n + 1) (d, w) * f ^ j =
          (f⁻¹ ^ j * k * f ^ j) ^ d.val *
            (f⁻¹ ^ (j + 1) * word f k N n w * f ^ (j + 1)) := by
        change f⁻¹ ^ j * (k ^ d.val * f⁻¹ * word f k N n w * f) * f ^ j = _
        have hp : (f⁻¹ ^ j * k * f ^ j) ^ d.val = f⁻¹ ^ j * k ^ d.val * f ^ j := by
          simpa only [inv_pow, inv_inv] using
            (show ((f ^ j)⁻¹ * k * ((f ^ j)⁻¹)⁻¹) ^ d.val =
              (f ^ j)⁻¹ * k ^ d.val * ((f ^ j)⁻¹)⁻¹ from conj_pow)
        rw [hp, pow_succ (f⁻¹) j, pow_succ' f j]
        simp [mul_assoc]
      rw [he]
      exact ((hcomm j).pow_right d.val).mul_right (ih (j + 1) w)
  intro N n w
  simpa using hc 0 N n w

private lemma separated_from_laminar_support (f k : ℝ ≃o ℝ) (l r : ℝ)
    (h : SupportIntervals.Moving k l r)
    (hpos : ∀ x : ℝ, l < x → x < r → x < k x)
    (hcomm : Commute k (f⁻¹ * k * f))
    (hfl : l < f⁻¹ l) (hfr : f⁻¹ r < r) : f⁻¹ r ≤ k (f⁻¹ l) := by
  let u := f⁻¹ l
  let v := f⁻¹ r
  have huv : u < v := f⁻¹.strictMono h.lt
  have hu : u < k u := hpos u hfl (huv.trans hfr)
  have hv : v < k v := hpos v (hfl.trans huv) hfr
  have hs : SupportIntervals.Moving (f⁻¹ * k * f) u v := by
    simpa only [inv_inv] using SupportIntervals.conjugate k f⁻¹ l r h
  have hkc : SupportIntervals.Moving (f⁻¹ * k * f) (k u) (k v) := by
    have ht := SupportIntervals.conjugate (f⁻¹ * k * f) k u v hs
    have he : k * (f⁻¹ * k * f) * k⁻¹ = f⁻¹ * k * f := by
      rw [hcomm.eq, mul_inv_cancel_right]
    rwa [he] at ht
  have hcf := SupportIntervals.crossfree (f⁻¹ * k * f) (f⁻¹ * k * f) (Commute.refl _) u v (k u) (k v) hs hkc
  rcases LineLamination.crossfree_of_sets u v (k u) (k v) huv (k.strictMono huv) hcf with hc | hc | hc | hc
  · exact False.elim (hu.not_ge hc.1)
  · exact False.elim (hv.not_ge hc.2)
  · exact hc
  · exact False.elim ((hu.trans (k.strictMono huv)).not_ge hc)

end PackingWords

namespace IntervalPacking

private lemma finite_length_bound {ι : Type*} [Fintype ι] (l r : ι → ℝ)
    (hl : ∀ i, 0 ≤ l i) (hr : ∀ i, r i ≤ 1) (hlr : ∀ i, l i ≤ r i)
    (hd : Pairwise (fun i j => Disjoint (Set.Ioo (l i) (r i)) (Set.Ioo (l j) (r j)))) :
    ∑ i, (r i - l i) ≤ 1 := by
  have hm (i : ι) : MeasureTheory.volume (Set.Ioo (l i) (r i)) ≠ ⊤ := by
    simp
  have he := MeasureTheory.measureReal_iUnion_fintype
    (μ := MeasureTheory.volume) hd (fun _ => measurableSet_Ioo) hm
  have hsub : (⋃ i, Set.Ioo (l i) (r i)) ⊆ Set.Icc (0 : ℝ) 1 := by
    intro x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    exact ⟨(hl i).trans hi.1.le, hi.2.le.trans (hr i)⟩
  have hb := MeasureTheory.measureReal_mono hsub
    (show MeasureTheory.volume (Set.Icc (0 : ℝ) 1) ≠ ⊤ by simp)
  rw [he] at hb
  simpa only [Real.volume_real_Ioo_of_le (hlr _), Real.volume_real_Icc_of_le zero_le_one,
    sub_zero] using hb

private lemma exponential_length_obstruction (L q : ℝ) (hL : 0 < L) (hq : 1 < q)
    (h : ∀ n : ℕ, L * q ^ n ≤ 1) : False := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (1 / L) hq
  have hn' : 1 < L * q ^ n := by
    have := (div_lt_iff₀ hL).mp hn
    rwa [mul_comm] at this
  exact (h n).not_gt hn'

private lemma embedding_interval_disjoint (i : ℝ ↪o ClosedUnitInterval) (a b c d : ℝ)
    (hab : a < b) (hcd : c < d) (hd : Disjoint (Set.Ioo a b) (Set.Ioo c d)) :
    Disjoint (Set.Ioo (i a : ℝ) (i b : ℝ)) (Set.Ioo (i c : ℝ) (i d : ℝ)) := by
  have hcf := LineLamination.crossfree_of_sets a b c d hab hcd (Or.inr (Or.inr hd))
  have hsep : b ≤ c ∨ d ≤ a := by
    by_cases hbc : b ≤ c
    · exact Or.inl hbc
    · right
      by_contra hda
      obtain ⟨x, hx, hx'⟩ := exists_between (max_lt (lt_min hab (lt_of_not_ge hda))
        (lt_min (lt_of_not_ge hbc) hcd))
      exact Set.disjoint_left.mp hd
        ⟨(le_max_left _ _).trans_lt hx, hx'.trans_le (min_le_left _ _)⟩
        ⟨(le_max_right _ _).trans_lt hx, hx'.trans_le (min_le_right _ _)⟩
  apply Set.disjoint_left.mpr
  intro x hx hy
  rcases hsep with h | h
  · exact (hx.2.trans_le (i.monotone h)).not_ge hy.1.le
  · exact (hy.2.trans_le (i.monotone h)).not_ge hx.1.le

private lemma powers_lower (f : ClosedUnitInterval ≃o ClosedUnitInterval) (c : ℝ) (hc : 0 ≤ c)
    (hbound : ∀ x y : ClosedUnitInterval, x ≤ y → c * ((y : ℝ) - x) ≤ (f y : ℝ) - f x)
    (n : ℕ) (x y : ClosedUnitInterval) (hxy : x ≤ y) :
    c ^ n * ((y : ℝ) - x) ≤ ((f ^ n) y : ℝ) - (f ^ n) x := by
  induction n generalizing x y with
  | zero => simp
  | succ n ih =>
    calc
      c ^ (n + 1) * ((y : ℝ) - x) = c ^ n * (c * ((y : ℝ) - x)) := by rw [pow_succ]; ring
      _ ≤ c ^ n * ((f y : ℝ) - f x) :=
        mul_le_mul_of_nonneg_left (hbound x y hxy) (pow_nonneg hc n)
      _ ≤ ((f ^ n) (f y) : ℝ) - (f ^ n) (f x) := ih (f x) (f y) (f.monotone hxy)
      _ = ((f ^ (n + 1)) y : ℝ) - (f ^ (n + 1)) x := by rw [pow_succ]; rfl

private lemma choose_ratio (N : ℕ) (c : ℝ) (h : 1 < (N : ℝ) * c) :
    ∃ d : ℝ, 0 < d ∧ d < 1 ∧ 1 < (N : ℝ) * c * d ^ (N + 2) := by
  have hc : Continuous (fun d : ℝ => (N : ℝ) * c * d ^ (N + 2)) :=
    by fun_prop
  have he := (tendsto_order.mp (hc.continuousAt (x := (1 : ℝ)))).1 1 (by simpa using h)
  obtain ⟨u, hu, hU⟩ := exists_Ioc_subset_of_mem_nhds he ⟨(0 : ℝ), zero_lt_one⟩
  obtain ⟨d, hd, hd₁⟩ := exists_between (max_lt hu (show (0 : ℝ) < 1 from zero_lt_one))
  exact ⟨d, (le_max_right _ _).trans_lt hd, hd₁, hU ⟨(le_max_left _ _).trans_lt hd, hd₁.le⟩⟩

private lemma expanding_support_c1_obstruction
    (F B : ClosedUnitInterval ≃o ClosedUnitInterval)
    (hF : ContDiffOn ℝ 1 (IntervalAction.extend F) (Set.Icc (0 : ℝ) 1))
    (hFi : ContDiffOn ℝ 1 (IntervalAction.extend F⁻¹) (Set.Icc (0 : ℝ) 1))
    (hB : ContDiffOn ℝ 1 (IntervalAction.extend B) (Set.Icc (0 : ℝ) 1))
    (hglobal : ∃ c : ℝ, 0 < c ∧ ∀ x y : ClosedUnitInterval, x ≤ y →
      c * ((y : ℝ) - x) ≤ (F⁻¹ y : ℝ) - F⁻¹ x)
    (f b : ℝ ≃o ℝ) (i : ℝ ↪o ClosedUnitInterval)
    (hfi : ∀ x : ℝ, F (i x) = i (f x)) (hbi : ∀ x : ℝ, B (i x) = i (b x))
    (l r : ℝ) (hbr : SupportIntervals.Moving b l r)
    (hpos : ∀ x : ℝ, l < x → x < r → x < b x)
    (hcomm : Commute b (f⁻¹ * b * f)) (hfl : f l < l) (hfr : r < f r)
    (R : ClosedUnitInterval) (hR₀ : 0 < (R : ℝ)) (hFR : F R = R) (hBR : B R = R)
    (hdb : IntervalAction.derivative B R = 1)
    (p₀ : ClosedUnitInterval)
    (hfa : ∀ x : ClosedUnitInterval, p₀ ≤ x → x ≤ R → x ≤ F x)
    (hmove : ∀ σ : ℝ, σ < (R : ℝ) → ∃ (a : ℝ ≃o ℝ) (A : ClosedUnitInterval ≃o ClosedUnitInterval),
      (∀ x : ℝ, A (i x) = i (a x)) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ x y : ClosedUnitInterval, x ≤ y →
        C * ((y : ℝ) - x) ≤ (A y : ℝ) - A x) ∧
      (∀ n : ℕ, Commute a (f⁻¹ ^ n * PositivePart.ofIso b * f ^ n)) ∧
      σ < (i (a l) : ℝ) ∧ p₀ ≤ i (a l) ∧ i (a r) ≤ R) : False := by
  let K := PositivePart.ofIso B
  let k := PositivePart.ofIso b
  have hk : ∀ x : ℝ, x ≤ k x := PositivePart.le_apply b
  have hK : ∀ x : ClosedUnitInterval, x ≤ K x := PositivePart.le_apply B
  have hKR : K R = R := PositivePart.fixed B hBR
  have hki : ∀ x : ℝ, K (i x) = i (k x) := PositivePart.equivariant i b B hbi
  have hil : l < f⁻¹ l := by have ht := f⁻¹.strictMono hfl; simpa using ht
  have hir : f⁻¹ r < r := by have ht := f⁻¹.strictMono hfr; simpa using ht
  have hsep : f⁻¹ r ≤ k (f⁻¹ l) :=
    (PackingWords.separated_from_laminar_support f b l r hbr hpos hcomm hil hir).trans
      (le_max_right _ _)
  have hpack := PackingWords.support_packing f k l r hbr.lt hk
    (PositivePart.fixed b hbr.left_fixed) (PositivePart.fixed b hbr.right_fixed) hil hir hsep
  obtain ⟨c, hc, hcF⟩ := hglobal
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / c)
  have hNc : 1 < (N : ℝ) * c := (div_lt_iff₀ hc).mp hN
  obtain ⟨d, hd, hd₁, hNd⟩ := choose_ratio N c hNc
  let D := IntervalAction.derivative F R
  let E := IntervalAction.derivative F⁻¹ R
  have hD : 0 < D := IntervalAction.derivative_positive F R hF hFi hFR
  have hE : 0 < E := by
    apply IntervalAction.derivative_positive F⁻¹ R hFi (by simpa using hF)
    apply F.injective
    rw [RelIso.apply_inv_self, hFR]
  have hDE : D * E = 1 := IntervalAction.derivative_reciprocal F R hF hFi hFR
  obtain ⟨σF, hσF₀, hσFR, hσF⟩ := IntervalAction.local_lower_at F R hR₀ hF (d * D)
    ((mul_lt_mul_of_pos_right hd₁ hD).trans_eq (one_mul D))
  obtain ⟨σI, hσI₀, hσIR, hσI⟩ := IntervalAction.local_lower_at F⁻¹ R hR₀ hFi (d * E)
    ((mul_lt_mul_of_pos_right hd₁ hE).trans_eq (one_mul E))
  obtain ⟨σB, hσB₀, hσBR, hσB⟩ := IntervalAction.local_lower_at B R hR₀ hB d
    (by rw [hdb]; exact hd₁)
  let σ := max σF (max σI σB)
  have hσR : σ < (R : ℝ) := max_lt hσFR (max_lt hσIR hσBR)
  obtain ⟨a, A, hai, hA, hacom, hσa, hp₀a, harR⟩ := hmove σ hσR
  obtain ⟨C, hC, hCA⟩ := hA
  let p := i (a l)
  have hpR : p ≤ R := (i.monotone (a.monotone hbr.lt.le)).trans harR
  have hF' : ∀ x, p ≤ x → x ≤ R → x ≤ F x :=
    fun x hx hR => hfa x (hp₀a.trans hx) hR
  have hf' : ∀ x y : ClosedUnitInterval, p ≤ x → x ≤ y → y ≤ R →
      d * D * ((y : ℝ) - x) ≤ (F y : ℝ) - F x := by
    intro x y hpx hxy hyR
    exact hσF x y ((le_max_left _ _).trans_lt (hσa.trans_le hpx)) hxy hyR
  have hi' : ∀ x y : ClosedUnitInterval, p ≤ x → x ≤ y → y ≤ R →
      d * E * ((y : ℝ) - x) ≤ (F⁻¹ y : ℝ) - F⁻¹ x := by
    intro x y hpx hxy hyR
    exact hσI x y (((le_max_left _ _).trans (le_max_right _ _)).trans_lt (hσa.trans_le hpx)) hxy hyR
  have hb' : ∀ x y : ClosedUnitInterval, p ≤ x → x ≤ y → y ≤ R →
      d * ((y : ℝ) - x) ≤ (K y : ℝ) - K x := by
    apply PositivePart.lower_bound B d hd₁.le p R
    intro x y hpx hxy hyR
    exact hσB x y (((le_max_right _ _).trans (le_max_right _ _)).trans_lt (hσa.trans_le hpx)) hxy hyR
  have hci : ∀ n x, (F⁻¹ ^ n) (i x) = i ((f⁻¹ ^ n) x) := by
    have hi (x : ℝ) : F⁻¹ (i x) = i (f⁻¹ x) := by
      apply F.injective
      rw [RelIso.apply_inv_self, hfi, RelIso.apply_inv_self]
    intro n x
    induction n generalizing x with
    | zero => rfl
    | succ n ih => rw [pow_succ', pow_succ']; change F⁻¹ ((F⁻¹ ^ n) (i x)) = _; rw [ih, hi]; rfl
  have hwt : ∀ n (w : PackingWords.Digits N n) x,
      PackingWords.word F K N n w (i x) = i (PackingWords.word f k N n w x) :=
    fun n w x => PackingWords.word_equivariant i f k F K hfi hki N n w x
  have hbd (n : ℕ) : l ≤ (f⁻¹ ^ n) l ∧ (f⁻¹ ^ n) r ≤ r := by
    induction n with
    | zero => exact ⟨le_rfl, le_rfl⟩
    | succ n ih =>
      rw [pow_succ']
      exact ⟨hil.le.trans (f⁻¹.monotone ih.1), (f⁻¹.monotone ih.2).trans hir.le⟩
  have hconst : d * D * d ^ N * (d * E) = d ^ (N + 2) := by
    calc
      d * D * d ^ N * (d * E) = d ^ N * d ^ 2 * (D * E) := by ring
      _ = d ^ (N + 2) := by rw [hDE, mul_one, pow_add]
  have hL : 0 < C * ((i r : ℝ) - i l) := mul_pos hC (sub_pos.mpr (i.strictMono hbr.lt))
  apply exponential_length_obstruction (C * ((i r : ℝ) - i l))
    ((N : ℝ) * c * d ^ (N + 2)) hL hNd
  intro n
  let X := A ((F⁻¹ ^ n) (i l))
  let Y := A ((F⁻¹ ^ n) (i r))
  have hX : X = i (a ((f⁻¹ ^ n) l)) := by
    dsimp only [X]
    rw [hci, hai]
  have hY : Y = i (a ((f⁻¹ ^ n) r)) := by
    dsimp only [Y]
    rw [hci, hai]
  have hXY : X < Y := A.strictMono ((F⁻¹ ^ n).strictMono (i.strictMono hbr.lt))
  have hpX : p ≤ X := by rw [hX]; exact i.monotone (a.monotone (hbd n).1)
  have hYR : Y ≤ R := by rw [hY]; exact (i.monotone (a.monotone (hbd n).2)).trans harR
  have hinit : C * c ^ n * ((i r : ℝ) - i l) ≤ (Y : ℝ) - X := by
    calc
      C * c ^ n * ((i r : ℝ) - i l) = C * (c ^ n * ((i r : ℝ) - i l)) := mul_assoc _ _ _
      _ ≤ C * (((F⁻¹ ^ n) (i r) : ℝ) - (F⁻¹ ^ n) (i l)) :=
        mul_le_mul_of_nonneg_left (powers_lower F⁻¹ c hc.le hcF n (i l) (i r) (i.monotone hbr.lt.le)) hC.le
      _ ≤ (Y : ℝ) - X := hCA _ _ ((F⁻¹ ^ n).monotone (i.monotone hbr.lt.le))
  have hlength (w : PackingWords.Digits N n) :
      d ^ ((N + 2) * n) * (C * c ^ n * ((i r : ℝ) - i l)) ≤
        (PackingWords.word F K N n w Y : ℝ) - PackingWords.word F K N n w X := by
    have ht := PackingWords.recursive_lower_bound F K p R hpR hF' hFR hK hKR (d * D) d (d * E)
      (mul_nonneg hd.le hD.le) hd.le hd₁.le (mul_nonneg hd.le hE.le) hf' hb' hi' N n w X Y hpX hXY.le hYR
    rw [hconst, ← pow_mul] at ht
    exact (mul_le_mul_of_nonneg_left hinit (pow_nonneg hd.le _)).trans ht
  have hdisj : Pairwise (fun u v : PackingWords.Digits N n =>
      Disjoint (Set.Ioo (PackingWords.word F K N n u X : ℝ) (PackingWords.word F K N n u Y : ℝ))
        (Set.Ioo (PackingWords.word F K N n v X : ℝ) (PackingWords.word F K N n v Y : ℝ))) := by
    intro u v huv
    have hcom (w : PackingWords.Digits N n) (x : ℝ) :
        PackingWords.word f k N n w (a x) = a (PackingWords.word f k N n w x) :=
      (congrArg (fun f : ℝ ≃o ℝ => f x) (PackingWords.commute_word_of f k a hacom N n w)).symm
    rw [hX, hY, hwt, hwt, hwt, hwt, hcom, hcom, hcom, hcom]
    let ia : ℝ ↪o ClosedUnitInterval := a.toOrderEmbedding.trans i
    exact embedding_interval_disjoint ia _ _ _ _
      ((PackingWords.word f k N n u).strictMono ((f⁻¹ ^ n).strictMono hbr.lt))
      ((PackingWords.word f k N n v).strictMono ((f⁻¹ ^ n).strictMono hbr.lt))
      ((hpack N n).2 huv)
  have hsum := finite_length_bound
    (fun w : PackingWords.Digits N n => (PackingWords.word F K N n w X : ℝ))
    (fun w => (PackingWords.word F K N n w Y : ℝ))
    (fun _ => (PackingWords.word F K N n _ X).property.1)
    (fun _ => (PackingWords.word F K N n _ Y).property.2)
    (fun _ => (PackingWords.word F K N n _).monotone hXY.le) hdisj
  have ht := (Finset.sum_le_sum (s := Finset.univ) (fun w _ => hlength w)).trans hsum
  simp only [Finset.sum_const, Finset.card_univ, PackingWords.card_digits, nsmul_eq_mul,
    Nat.cast_pow] at ht
  calc
    C * ((i r : ℝ) - i l) * ((N : ℝ) * c * d ^ (N + 2)) ^ n =
        (N : ℝ) ^ n * (d ^ ((N + 2) * n) * (C * c ^ n * ((i r : ℝ) - i l))) := by
      rw [mul_pow, mul_pow, pow_mul]
      ring
    _ ≤ 1 := ht

end IntervalPacking

namespace ExpandingSupport

private lemma expanding_endpoints (f : ℝ ≃o ℝ) (l r : ℝ) (hl : f l < l) (hr : r < f r) :
    (∀ n : ℕ, (f ^ n) l ≤ l ∧ r ≤ (f ^ n) r) ∧
      (∀ n : ℕ, (f ^ (n + 1)) l < l) ∧ StrictMono (fun n : ℕ => (f ^ n) r) := by
  have hlp : ∀ n : ℕ, (f ^ n) l ≤ l := by
    intro n
    induction n with
    | zero => exact le_rfl
    | succ n ih => rw [pow_succ']; exact (f.monotone ih).trans hl.le
  have hrp : ∀ n : ℕ, r ≤ (f ^ n) r := by
    intro n
    induction n with
    | zero => exact le_rfl
    | succ n ih => rw [pow_succ']; exact hr.le.trans (f.monotone ih)
  refine ⟨fun n => ⟨hlp n, hrp n⟩, fun n => ?_, ?_⟩
  · rw [pow_succ']
    exact (f.monotone (hlp n)).trans_lt hl
  · apply strictMono_nat_of_lt_succ
    intro n
    rw [pow_succ]
    exact (f ^ n).strictMono hr

private lemma lamp_fixed_outer (f b : ℝ ≃o ℝ) (l r : ℝ) (hb : SupportIntervals.Moving b l r)
    (hfl : f l < l) (hfr : r < f r)
    (hcomm : ∀ n : ℕ, Commute (f ^ n * b * (f ^ n)⁻¹) b) :
    ∀ n : ℕ, b ((f ^ n) r) = (f ^ n) r := by
  intro n
  obtain ⟨p, hlp, hpr⟩ := exists_between hb.lt
  have hbp₀ : l < b p := hb.left_fixed.symm.trans_lt (b.strictMono hlp)
  have hbp₁ : b p < r := (b.strictMono hpr).trans_eq hb.right_fixed
  have hout := (expanding_endpoints f l r hfl hfr).1 n
  have hn := SupportIntervals.conjugate b (f ^ n) l r hb
  exact (SupportIntervals.commute_preserves_component (f ^ n * b * (f ^ n)⁻¹) b
    (hcomm n) _ _ hn p (hout.1.trans_lt hlp) (hpr.trans_le hout.2)
    (hout.1.trans_lt hbp₀) (hbp₁.trans_le hout.2)).2

private lemma cofinal_support (f : ℝ ≃o ℝ) (l r : ℝ) (h : SupportIntervals.Moving f l r)
    (hp : ∀ x : ℝ, l < x → x < r → x < f x)
    (x y : ℝ) (hlx : l < x) (hxr : x < r) (hyr : y < r) :
    ∃ n : ℕ, y < (f ^ n) x := by
  have hs := SupportIntervals.supremum_orbit f l r h hp x hlx hxr
  by_contra hn
  have ht : sSup (Set.range (fun n : ℕ => (f ^ n) x)) ≤ y :=
    csSup_le (Set.range_nonempty _) (by rintro _ ⟨n, rfl⟩; exact le_of_not_gt (fun h => hn ⟨n, h⟩))
  rw [hs] at ht
  exact hyr.not_ge ht

private lemma c1_exclusion {G : Type*} [Group G]
    (φ : G →* (ClosedUnitInterval ≃o ClosedUnitInterval))
    (hC1 : ∀ g : G, ContDiffOn ℝ 1 (IntervalAction.extend (φ g)) (Set.Icc (0 : ℝ) 1))
    (ψ : G →* (ℝ ≃o ℝ)) (i : ℝ ↪o ClosedUnitInterval)
    (hei : ∀ (g : G) (x : ℝ), φ g (i x) = i (ψ g x))
    (g b : G) (l r : ℝ) (hb : SupportIntervals.Moving (ψ b) l r)
    (hpos : ∀ x : ℝ, l < x → x < r → x < ψ b x)
    (hfl : ψ g l < l) (hfr : r < ψ g r)
    (hcomm : ∀ m n : ℤ, Commute (ψ (g ^ m * b * g ^ (-m))) (ψ (g ^ n * b * g ^ (-n)))) : False := by
  let F := φ g
  let B := φ b
  let f := ψ g
  let k := ψ b
  let s (n : ℕ) : ClosedUnitInterval := i ((f ^ n) r)
  let R : ClosedUnitInterval := sSup (Set.range s)
  have hsn (n : ℕ) : s n ≤ R := le_sSup ⟨n, rfl⟩
  have hsm : StrictMono s := i.strictMono.comp (expanding_endpoints f l r hfl hfr).2.2
  have hFseq (n : ℕ) : F (s n) = s (n + 1) := by
    change φ g (i ((ψ g ^ n) r)) = i ((ψ g ^ (n + 1)) r)
    rw [hei, pow_succ']
    rfl
  have hkb (n : ℕ) : Commute (f ^ n * k * (f ^ n)⁻¹) k := by
    have ht := hcomm (n : ℤ) 0
    simpa [map_mul, map_zpow] using ht
  have hkseq (n : ℕ) : k ((f ^ n) r) = (f ^ n) r :=
    lamp_fixed_outer f k l r hb hfl hfr hkb n
  have hBseq (n : ℕ) : B (s n) = s n := by
    change φ b (i ((f ^ n) r)) = i ((f ^ n) r)
    rw [hei, hkseq]
  have hFR : F R = R := by
    apply le_antisymm
    · apply (F.isLUB_image'.mpr (isLUB_sSup (Set.range s))).2
      rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
      rw [hFseq]
      exact hsn _
    · apply sSup_le
      rintro _ ⟨n, rfl⟩
      exact (hsm (Nat.lt_succ_self n)).le.trans ((hFseq n).symm.trans_le (F.monotone (hsn n)))
  have hBR : B R = R := by
    apply le_antisymm
    · apply (B.isLUB_image'.mpr (isLUB_sSup (Set.range s))).2
      rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
      rw [hBseq]
      exact hsn _
    · apply sSup_le
      rintro _ ⟨n, rfl⟩
      exact (hBseq n).symm.trans_le (B.monotone (hsn n))
  have hsR (n : ℕ) : s n < R := (hsm (Nat.lt_succ_self n)).trans_le (hsn (n + 1))
  have hR₀ : 0 < (R : ℝ) := (s 0).property.1.trans_lt (hsR 0)
  have hcofinal (σ : ℝ) (hσ : σ < (R : ℝ)) : ∃ n : ℕ, σ < (s n : ℝ) := by
    have hRn : (R : ℝ) = sSup (Set.range (fun n => (s n : ℝ))) := by
      dsimp only [R]
      rw [Set.Icc.coe_sSup zero_le_one (Set.range_nonempty _), ← Set.range_comp]
      rfl
    rw [hRn] at hσ
    by_contra hn
    have ht : sSup (Set.range (fun n => (s n : ℝ))) ≤ σ :=
      csSup_le (Set.range_nonempty _) (by rintro _ ⟨n, rfl⟩; exact le_of_not_gt (fun h => hn ⟨n, h⟩))
    exact hσ.not_ge ht
  have hdb : IntervalAction.derivative B R = 1 :=
    IntervalAction.derivative_fixed_accumulation B R (hC1 b) hBR (fun σ hσ => by
      obtain ⟨n, hn⟩ := hcofinal σ hσ
      exact ⟨s n, hn, hsR n, hBseq n⟩)
  have hfa : ∀ x : ClosedUnitInterval, s 0 ≤ x → x ≤ R → x ≤ F x := by
    intro x h0x hxR
    by_contra hn
    have hFx : F x < x := lt_of_not_ge hn
    have hnx (n : ℕ) : s n ≤ x := by
      induction n with
      | zero => exact h0x
      | succ n ih => rw [← hFseq]; exact (F.monotone ih).trans hFx.le
    have hRx : R ≤ x := sSup_le (by rintro _ ⟨n, rfl⟩; exact hnx n)
    have hx : x = R := le_antisymm hxR hRx
    rw [hx, hFR] at hFx
    exact hFx.false
  have hBi : ContDiffOn ℝ 1 (IntervalAction.extend F⁻¹) (Set.Icc (0 : ℝ) 1) := by
    change ContDiffOn ℝ 1 (IntervalAction.extend (φ g)⁻¹) _
    rw [← map_inv]
    exact hC1 g⁻¹
  have hglobal : ∃ c : ℝ, 0 < c ∧ ∀ x y : ClosedUnitInterval, x ≤ y →
      c * ((y : ℝ) - x) ≤ (F⁻¹ y : ℝ) - F⁻¹ x := by
    obtain ⟨c, hc, hcf⟩ := IntervalAction.positive_lower_length_bound φ hC1 g⁻¹
    exact ⟨c, hc, by simpa [map_inv] using hcf⟩
  have hc₀ : Commute k (f⁻¹ * k * f) := by
    have ht := hcomm 0 (-1)
    simpa [map_mul, map_zpow] using ht
  apply IntervalPacking.expanding_support_c1_obstruction F B (hC1 g) hBi (hC1 b) hglobal
    f k i (hei g) (hei b) l r hb hpos hc₀ hfl hfr R hR₀ hFR hBR hdb (s 0) hfa
  intro σ hσ
  obtain ⟨n, hn⟩ := hcofinal σ hσ
  let m := n + 1
  let t := g ^ m * b * (g ^ m)⁻¹
  have ht : ψ t = f ^ m * k * (f ^ m)⁻¹ := by simp [t, map_mul, map_pow, f, k]
  have htl : (f ^ m) l < l := (expanding_endpoints f l r hfl hfr).2.1 n
  have htr : (f ^ n) r < (f ^ m) r := (expanding_endpoints f l r hfl hfr).2.2 (Nat.lt_succ_self n)
  have htm := SupportIntervals.conjugate k (f ^ m) l r hb
  rw [← ht] at htm
  have htp : ∀ x : ℝ, (f ^ m) l < x → x < (f ^ m) r → x < ψ t x := by
    intro x hx₀ hx₁
    have hx₀' : l < (f ^ m)⁻¹ x := by have hh := (f ^ m)⁻¹.strictMono hx₀; simpa using hh
    have hx₁' : (f ^ m)⁻¹ x < r := by have hh := (f ^ m)⁻¹.strictMono hx₁; simpa using hh
    have hh := (f ^ m).strictMono (hpos _ hx₀' hx₁')
    simpa [ht] using hh
  obtain ⟨q, hq⟩ := cofinal_support (ψ t) _ _ htm htp l ((f ^ n) r) htl
    (hb.lt.trans_le ((expanding_endpoints f l r hfl hfr).1 m).2) htr
  let a := ψ (t ^ q)
  let A := φ (t ^ q)
  have haseq : a l > (f ^ n) r := by simpa [a, map_pow] using hq
  have hacomm (j : ℕ) : Commute a (f⁻¹ ^ j * PositivePart.ofIso k * f ^ j) := by
    have ht' := hcomm (m : ℤ) (-(j : ℤ))
    have ht'' : Commute (ψ t) (f⁻¹ ^ j * k * f ^ j) := by
      simpa [t, f, k, map_mul, map_zpow, zpow_natCast, zpow_neg] using ht'
    have hp := PositivePart.commute (f⁻¹ ^ j * k * f ^ j) (ψ t) ht''
    have heq : PositivePart.ofIso (f⁻¹ ^ j * k * f ^ j) = f⁻¹ ^ j * PositivePart.ofIso k * f ^ j := by
      ext x
      change max x ((f⁻¹ ^ j) (k ((f ^ j) x))) = (f⁻¹ ^ j) (max ((f ^ j) x) (k ((f ^ j) x)))
      rw [(f⁻¹ ^ j).monotone.map_max]
      simp
    rw [heq] at hp
    change Commute (ψ (t ^ q)) _
    rw [map_pow]
    exact hp.pow_left q
  have hAR : A R = R := by
    have hFp (n : ℕ) : (F ^ n) R = R := by
      induction n with
      | zero => rfl
      | succ n ih => rw [pow_succ']; change F ((F ^ n) R) = R; rw [ih, hFR]
    have hFip : (F ^ m)⁻¹ R = R := by apply (F ^ m).injective; rw [RelIso.apply_inv_self, hFp]
    have htR : φ t R = R := by simp [t, map_mul, map_pow, hFp, hFip, hBR, F, B] at *
    change (φ (t ^ q)) R = R
    rw [map_pow]
    have hp : ∀ z : ℕ, (φ t ^ z) R = R := by
      intro z
      induction z with
      | zero => rfl
      | succ z ih => rw [pow_succ']; change φ t ((φ t ^ z) R) = R; rw [ih, htR]
    exact hp q
  refine ⟨a, A, hei (t ^ q), IntervalAction.positive_lower_length_bound φ hC1 (t ^ q),
    hacomm, hn.trans (i.strictMono haseq), ?_, ?_⟩
  · exact ((hsm.monotone (Nat.zero_le n)).trans (i.monotone haseq.le))
  · have hir : i r ≤ R := hsn 0
    have hh := A.monotone hir
    rw [hAR, hei] at hh
    exact hh

private lemma nonfree_image_impossible {G : Type*} [Group G]
    (φ : G →* (ClosedUnitInterval ≃o ClosedUnitInterval))
    (hC1 : ∀ g : G, ContDiffOn ℝ 1 (IntervalAction.extend (φ g)) (Set.Icc (0 : ℝ) 1))
    (ψ : G →* (ℝ ≃o ℝ)) (i : ℝ ↪o ClosedUnitInterval)
    (hei : ∀ (g : G) (x : ℝ), φ g (i x) = i (ψ g x))
    (hdense : ∀ x : ℝ, DenseRange (fun g : G => ψ g x))
    (A : Subgroup ψ.range) [A.Normal] (hcomm : ∀ a b : A, a * b = b * a)
    (hirr : ∀ x : ℝ, ∃ a : A, (a.val.val) x ≠ x)
    (a : A) (hnotid : a ≠ 1) (p : ℝ) (hp : a.val.val p = p) : False := by
  let ρ := ψ.rangeRestrict
  obtain ⟨b, hb⟩ := ψ.rangeRestrict_surjective a.val
  have hbi : ψ b = a.val.val := congrArg Subtype.val hb
  have hmove : ∃ q : ℝ, a.val.val q ≠ q := by
    by_contra hn
    apply hnotid
    apply Subtype.ext
    apply Subtype.ext
    ext q
    by_contra hq
    exact hn ⟨q, by simpa using hq⟩
  let η := ψ.range.subtype.comp A.subtype
  have heq (c : A) : η c = c.val.val := rfl
  have hFix (c : A) : a.val.val (c.val.val p) = c.val.val p := by
    have ht := congrArg (fun a : A => a.val.val p) (hcomm a c)
    simpa [hp] using ht
  have hunb₁ : ∀ x : ℝ, ∃ y : ℝ, x < y ∧ a.val.val y = y := by
    intro x
    obtain ⟨c, hc⟩ := LineAction.orbit_cofinal η hirr p x
    exact ⟨c.val.val p, hc, hFix c⟩
  have hunb₂ : ∀ x : ℝ, ∃ y : ℝ, y < x ∧ a.val.val y = y := by
    intro x
    obtain ⟨c, hc⟩ := LineAction.orbit_coinitial η hirr p x
    exact ⟨c.val.val p, hc, hFix c⟩
  obtain ⟨q, hq⟩ := hmove
  obtain ⟨l, r, _, _, hbr⟩ := SupportIntervals.exists_moving a.val.val q hq (hunb₂ q) (hunb₁ q)
  have hseed : ∀ g : G, LineLamination.CrossFree l r (ψ g l) (ψ g r) := by
    intro g
    let c := MulAut.conjNormal (H := A) (ρ g) a
    have hc : c.val.val = ψ g * a.val.val * (ψ g)⁻¹ := rfl
    have hcom : Commute a.val.val c.val.val := by
      exact congrArg (fun a : A => a.val.val) (hcomm a c)
    have hmc : SupportIntervals.Moving c.val.val (ψ g l) (ψ g r) := by
      rw [hc]
      exact SupportIntervals.conjugate a.val.val (ψ g) l r hbr
    exact LineLamination.crossfree_of_sets l r _ _ hbr.lt ((ψ g).strictMono hbr.lt)
      (SupportIntervals.crossfree _ _ hcom _ _ _ _ hbr hmc)
  obtain ⟨g, hgl, hgr⟩ := LineLamination.seed_has_expanding_translate ψ hdense ⟨(l, r), hbr.lt⟩ hseed
  have hconj (c : A) (m n : ℤ) :
      Commute (ψ g ^ m * c.val.val * (ψ g ^ m)⁻¹) (ψ g ^ n * c.val.val * (ψ g ^ n)⁻¹) := by
    let u := MulAut.conjNormal (H := A) (ρ g ^ m) c
    let v := MulAut.conjNormal (H := A) (ρ g ^ n) c
    have ht := congrArg (fun c : A => c.val.val) (hcomm u v)
    exact ht
  have hconjs : ∀ m n : ℤ,
      Commute (ψ (g ^ m * b * g ^ (-m))) (ψ (g ^ n * b * g ^ (-n))) := by
    intro m n
    simpa only [map_mul, map_zpow, zpow_neg, map_inv, hbi] using hconj a m n
  rcases SupportIntervals.positive_or_negative a.val.val l r hbr with hpos | hneg
  · rw [← hbi] at hbr hpos
    exact c1_exclusion φ hC1 ψ i hei g b l r hbr hpos hgl hgr hconjs
  · have hbr' : SupportIntervals.Moving (ψ b⁻¹) l r := by
      rw [map_inv, hbi]
      exact SupportIntervals.inverse _ _ _ hbr
    have hpos : ∀ x : ℝ, l < x → x < r → x < ψ b⁻¹ x := by
      intro x hx₀ hx₁
      let k := a.val.val
      have hy₀ : l < k⁻¹ x := by
        have hh := k⁻¹.strictMono hx₀
        have hl : k⁻¹ l = l := (SupportIntervals.inverse k l r hbr).left_fixed
        rwa [hl] at hh
      have hy₁ : k⁻¹ x < r := by
        have hh := k⁻¹.strictMono hx₁
        have hr : k⁻¹ r = r := (SupportIntervals.inverse k l r hbr).right_fixed
        rwa [hr] at hh
      have hh := hneg _ hy₀ hy₁
      rw [map_inv, hbi]
      change k (k⁻¹ x) < k⁻¹ x at hh
      rwa [RelIso.apply_inv_self] at hh
    have hc' : ∀ m n : ℤ,
        Commute (ψ (g ^ m * b⁻¹ * g ^ (-m))) (ψ (g ^ n * b⁻¹ * g ^ (-n))) := by
      intro m n
      have ht := hconj a⁻¹ m n
      change Commute (ψ g ^ m * (a.val.val)⁻¹ * (ψ g ^ m)⁻¹)
        (ψ g ^ n * (a.val.val)⁻¹ * (ψ g ^ n)⁻¹) at ht
      simpa only [map_mul, map_zpow, map_inv, zpow_neg, hbi] using ht
    exact c1_exclusion φ hC1 ψ i hei g b⁻¹ l r hbr' hpos hgl hgr hc'

end ExpandingSupport

namespace AffineModel

private lemma minimal_smooth_model {G : Type*} [Group G]
    (hvirt : ∃ N : Subgroup G, N.Normal ∧ N.FiniteIndex ∧ Group.IsSolvable N)
    (φ : G →* (ClosedUnitInterval ≃o ClosedUnitInterval))
    (hC1 : ∀ g : G, ContDiffOn ℝ 1 (IntervalAction.extend (φ g)) (Set.Icc (0 : ℝ) 1))
    (ψ : G →* (ℝ ≃o ℝ)) (i : ℝ ↪o ClosedUnitInterval)
    (hei : ∀ (g : G) (x : ℝ), φ g (i x) = i (ψ g x))
    (hdense : ∀ x : ℝ, DenseRange (fun g : G => ψ g x)) :
    ∃ χ : G →* (ℝ ≃o ℝ), (∀ g : G, AffineAction.IsAffine (χ g)) ∧
      (∀ x : ℝ, ∃ g : G, χ g x ≠ x) ∧
      ∃ H : ℝ → ℝ, Monotone H ∧ ∀ (g : G) (x : ℝ), H (ψ g x) = χ g (H x) := by
  let K := ψ.range
  let ρ : K →* (ℝ ≃o ℝ) := K.subtype
  have hKvirt := SolvableAlgebra.virtually_solvable_image hvirt ψ.rangeRestrict ψ.rangeRestrict_surjective
  have hKfaith : Function.Injective ρ := K.subtype_injective
  have hKdense : ∀ x : ℝ, DenseRange (fun g : K => ρ g x) := by
    intro x
    apply (hdense x).mono
    rintro _ ⟨g, rfl⟩
    exact ⟨ψ.rangeRestrict g, rfl⟩
  have hKn : ∃ g : K, g ≠ 1 := by
    obtain ⟨_, ⟨g, rfl⟩, hg, _⟩ := (hKdense 0).exists_between (show (0 : ℝ) < 1 from zero_lt_one)
    refine ⟨g, fun h => ?_⟩
    change 0 < ρ g 0 at hg
    rw [h, map_one, RelIso.one_apply] at hg
    exact hg.false
  obtain ⟨A, hAn, hAne, hAcomm⟩ := SolvableAlgebra.abelian_normal_exists K hKvirt ρ hKfaith hKn
  let : A.Normal := hAn
  have hAirr := MinimalNormalAction.no_common_fixed ρ hKdense hKfaith A hAne
  have hAfree : ∀ a : A, (∃ x : ℝ, ρ a x = x) → a = 1 := by
    intro a hx
    by_contra ha
    obtain ⟨x, hx⟩ := hx
    exact ExpandingSupport.nonfree_image_impossible φ hC1 ψ i hei hdense A hAcomm hAirr a ha x hx
  obtain ⟨χ, hχAff, hχIrr, H, hHm, hHe⟩ :=
    NormalTranslation.free_normal_affine hKvirt ρ A hAcomm hAfree hAirr
  refine ⟨χ.comp ψ.rangeRestrict, fun g => hχAff _, ?_, H, hHm, ?_⟩
  · intro x
    obtain ⟨g, hg⟩ := hχIrr x
    obtain ⟨g, rfl⟩ := ψ.rangeRestrict_surjective g
    exact ⟨g, hg⟩
  · intro g x
    exact hHe (ψ.rangeRestrict g) x

end AffineModel

namespace IntervalCoordinates

private def inclusion : OpenUnitInterval ↪o ClosedUnitInterval where
  toFun x := ⟨x, x.property.1.le, x.property.2.le⟩
  inj' _ _ h := Subtype.ext (congrArg (fun z : ClosedUnitInterval => (z : ℝ)) h)
  map_rel_iff' := Iff.rfl

private noncomputable def lineAction {G : Type*} [Group G]
    (φ : G →* (ClosedUnitInterval ≃o ClosedUnitInterval)) : G →* (ℝ ≃o ℝ) :=
  (conjugate line).comp (IntervalAction.interiorAction φ)

private lemma lineAction_apply {G : Type*} [Group G]
    (φ : G →* (ClosedUnitInterval ≃o ClosedUnitInterval)) (g : G) (x : ℝ) :
    lineAction φ g x = line (IntervalAction.interiorAction φ g (line.symm x)) := rfl

private lemma inclusion_lineAction {G : Type*} [Group G]
    (φ : G →* (ClosedUnitInterval ≃o ClosedUnitInterval)) (g : G) (x : ℝ) :
    inclusion (line.symm (lineAction φ g x)) = φ g (inclusion (line.symm x)) := by
  rw [lineAction_apply, line.symm_apply_apply]
  rfl

private lemma lineAction_irreducible {G : Type*} [Group G]
    (φ : G →* (ClosedUnitInterval ≃o ClosedUnitInterval))
    (hirr : ∀ x : ClosedUnitInterval, 0 < (x : ℝ) → (x : ℝ) < 1 → ∃ g : G, φ g x ≠ x) :
    ∀ x : ℝ, ∃ g : G, lineAction φ g x ≠ x := by
  intro x
  obtain ⟨g, hg⟩ := hirr (inclusion (line.symm x)) (line.symm x).property.1 (line.symm x).property.2
  refine ⟨g, fun hx => hg ?_⟩
  rw [← inclusion_lineAction, hx]

private noncomputable def extendInterior (H : OpenUnitInterval → ℝ) (x : ℝ) : ℝ :=
  if hx : x ∈ Set.Ioo (0 : ℝ) 1 then H ⟨x, hx⟩ else 0

private lemma extendInterior_coe (H : OpenUnitInterval → ℝ) (x : OpenUnitInterval) :
    extendInterior H x = H x := by
  simp [extendInterior, x.property]

private lemma extendInterior_monotone (H : OpenUnitInterval → ℝ) (hm : Monotone H) :
    MonotoneOn (extendInterior H) (Set.Ioo (0 : ℝ) 1) := by
  intro x hx y hy hxy
  rw [show extendInterior H x = H ⟨x, hx⟩ from extendInterior_coe H ⟨x, hx⟩,
    show extendInterior H y = H ⟨y, hy⟩ from extendInterior_coe H ⟨y, hy⟩]
  exact hm hxy

private lemma extend_semiconjugacy {G : Type*} [Group G]
    (φ : G →* (ClosedUnitInterval ≃o ClosedUnitInterval)) (ψ : G →* (ℝ ≃o ℝ))
    (H : ℝ → ℝ) (hm : Monotone H)
    (he : ∀ (g : G) (x : ℝ), H (lineAction φ g x) = ψ g (H x)) :
    ∃ h : ℝ → ℝ, MonotoneOn h (Set.Ioo (0 : ℝ) 1) ∧
      ∀ (g : G) (x : ClosedUnitInterval), 0 < (x : ℝ) → (x : ℝ) < 1 →
        h (φ g x : ℝ) = ψ g (h x) := by
  let h : ℝ → ℝ := extendInterior (fun x => H (line x))
  refine ⟨h, extendInterior_monotone _ (hm.comp line.monotone), ?_⟩
  intro g x hx₀ hx₁
  let y : OpenUnitInterval := ⟨x, hx₀, hx₁⟩
  have hxy : inclusion y = x := Subtype.ext rfl
  have hg : inclusion (IntervalAction.interiorAction φ g y) = φ g x := by
    change φ g (inclusion y) = φ g x
    rw [hxy]
  have ht := he g (line y)
  rw [lineAction_apply, line.symm_apply_apply] at ht
  change h (φ g x : ℝ) = ψ g (h x)
  rw [← hg]
  change extendInterior (fun x => H (line x)) (IntervalAction.interiorAction φ g y : ℝ) =
    ψ g (extendInterior (fun x => H (line x)) (y : ℝ))
  rw [extendInterior_coe, extendInterior_coe]
  exact ht

private lemma embedding_from_model {G : Type*} [Group G]
    (φ : G →* (ClosedUnitInterval ≃o ClosedUnitInterval)) (ψ : G →* (ℝ ≃o ℝ))
    (H : ℝ → ℝ) (hm : Monotone H)
    (he : ∀ (g : G) (x : ℝ), H (lineAction φ g x) = ψ g (H x))
    (hd : ∀ x : ℝ, DenseRange (fun g : G => ψ g x)) :
    ∃ i : ℝ ↪o ClosedUnitInterval, ∀ (g : G) (x : ℝ), φ g (i x) = i (ψ g x) := by
  have hHd : DenseRange H := by
    apply (hd (H 0)).mono
    rintro _ ⟨g, rfl⟩
    exact ⟨lineAction φ g 0, he g 0⟩
  have hs : Function.Surjective H := LineAction.monotone_surjective H hm hHd
  let i := ((MonotoneFibers.embedding H hm hs).trans line.symm.toOrderEmbedding).trans inclusion
  refine ⟨i, fun g x => ?_⟩
  change φ g (inclusion (line.symm (MonotoneFibers.rightInverse H x))) =
    inclusion (line.symm (MonotoneFibers.rightInverse H (ψ g x)))
  rw [← inclusion_lineAction, MonotoneFibers.equivariant (lineAction φ) ψ H hm hs he]

private lemma affine_semiconjugacy {G : Type*} [Group G] [Group.FG G]
    (hvirt : ∃ N : Subgroup G, N.Normal ∧ N.FiniteIndex ∧ Group.IsSolvable N)
    (φ : G →* (ClosedUnitInterval ≃o ClosedUnitInterval))
    (hC1 : ∀ g : G, ContDiffOn ℝ 1 (IntervalAction.extend (φ g)) (Set.Icc (0 : ℝ) 1))
    (hirr : ∀ x : ClosedUnitInterval, 0 < (x : ℝ) → (x : ℝ) < 1 → ∃ g : G, φ g x ≠ x) :
    ∃ ψ : G →* (ℝ ≃o ℝ), (∀ g : G, AffineAction.IsAffine (ψ g)) ∧
      (∀ x : ℝ, ∃ g : G, ψ g x ≠ x) ∧
      ∃ h : ℝ → ℝ, MonotoneOn h (Set.Ioo (0 : ℝ) 1) ∧
        ∀ (g : G) (x : ClosedUnitInterval), 0 < (x : ℝ) → (x : ℝ) < 1 →
          h (φ g x : ℝ) = ψ g (h x) := by
  obtain ⟨ψ, htype, hψirr, H, hHm, hHe⟩ :=
    LineAction.minimal_model (lineAction φ) (lineAction_irreducible φ hirr)
  rcases htype with hdense | htrans
  · obtain ⟨i, hei⟩ := embedding_from_model φ ψ H hHm hHe hdense
    obtain ⟨χ, hχAff, hχIrr, K, hKm, hKe⟩ :=
      AffineModel.minimal_smooth_model hvirt φ hC1 ψ i hei hdense
    have hKH : ∀ (g : G) (x : ℝ), (K ∘ H) (lineAction φ g x) = χ g ((K ∘ H) x) := by
      intro g x
      simp only [Function.comp_apply, hHe, hKe]
    obtain ⟨h, hm, he⟩ := extend_semiconjugacy φ χ (K ∘ H) (hKm.comp hHm) hKH
    exact ⟨χ, hχAff, hχIrr, h, hm, he⟩
  · obtain ⟨h, hm, he⟩ := extend_semiconjugacy φ ψ H hHm hHe
    refine ⟨ψ, ?_, hψirr, h, hm, he⟩
    intro g
    obtain ⟨b, hb⟩ := htrans g
    exact ⟨1, b, zero_lt_one, fun x => by simpa using hb x⟩

end IntervalCoordinates

namespace DigitWords

private def Digits : ℕ → Type
  | 0 => PUnit
  | n + 1 => Bool × Digits n

private instance digitsFintype : (n : ℕ) → Fintype (Digits n)
  | 0 => inferInstanceAs (Fintype PUnit)
  | n + 1 => @instFintypeProd Bool (Digits n) inferInstance (digitsFintype n)

private lemma card_digits (n : ℕ) : Fintype.card (Digits n) = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Fintype.card (Bool × Digits n) = 2 ^ (n + 1)
    rw [Fintype.card_prod, Fintype.card_bool, ih, pow_succ']

private def word {M : Type*} [Monoid M] (a b : M) : (n : ℕ) → Digits n → M
  | 0, _ => 1
  | n + 1, w => word a b n w.2 * (if w.1 then b else 1) * a

private lemma map_word {M N : Type*} [Monoid M] [Monoid N]
    (f : M →* N) (a b : M) (n : ℕ) (w : Digits n) :
    f (word a b n w) = word (f a) (f b) n w := by
  induction n with
  | zero => exact f.map_one
  | succ n ih =>
    rcases w with ⟨i, w⟩
    cases i <;> simp [word, map_mul, ih]

private noncomputable def value (lam β : ℝ) : (n : ℕ) → Digits n → ℝ
  | 0, _ => 0
  | n + 1, w => value lam β n w.2 + if w.1 then lam ^ n * β else 0

private lemma value_nonneg (lam β : ℝ) (hlam : 0 ≤ lam) (hβ : 0 ≤ β)
    (n : ℕ) (w : Digits n) : 0 ≤ value lam β n w := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rcases w with ⟨i, w⟩
    cases i
    · simpa [value] using ih w
    · exact add_nonneg (ih w) (mul_nonneg (pow_nonneg hlam n) hβ)

private lemma value_lt (lam β : ℝ) (hlam : 2 < lam) (hβ : 0 < β)
    (n : ℕ) (w : Digits n) : value lam β n w < lam ^ n * β := by
  have hlam₀ : 0 < lam := lt_trans (by norm_num) hlam
  induction n with
  | zero => simpa [value] using hβ
  | succ n ih =>
    have hp : 0 < lam ^ n * β := mul_pos (pow_pos hlam₀ n) hβ
    have hs : 2 * (lam ^ n * β) < lam ^ (n + 1) * β := by
      calc
        2 * (lam ^ n * β) < lam * (lam ^ n * β) := mul_lt_mul_of_pos_right hlam hp
        _ = lam ^ (n + 1) * β := by rw [pow_succ']; ring
    rcases w with ⟨i, w⟩
    cases i
    · have hi := ih w
      simp only [value, Bool.false_eq_true, ↓reduceIte, add_zero]
      linarith
    · simp only [value, ↓reduceIte]
      calc
        value lam β n w + lam ^ n * β < lam ^ n * β + lam ^ n * β :=
          add_lt_add_of_lt_of_le (ih w) le_rfl
        _ = 2 * (lam ^ n * β) := by ring
        _ < lam ^ (n + 1) * β := hs

private lemma value_injective (lam β : ℝ) (hlam : 2 < lam) (hβ : 0 < β)
    (n : ℕ) : Function.Injective (value lam β n) := by
  have hlam₀ : 0 ≤ lam := le_trans (by norm_num) hlam.le
  induction n with
  | zero =>
    change Function.Injective (fun _ : PUnit => (0 : ℝ))
    exact fun _ _ _ => Subsingleton.elim _ _
  | succ n ih =>
    rintro ⟨i, u⟩ ⟨j, v⟩ h
    cases i <;> cases j
    · simp only [value, Bool.false_eq_true, ↓reduceIte, add_zero] at h
      exact congrArg (fun w => (false, w)) (ih h)
    · simp only [value, Bool.false_eq_true, ↓reduceIte, add_zero] at h
      have h₁ := value_lt lam β hlam hβ n u
      have h₂ := value_nonneg lam β hlam₀ hβ.le n v
      exfalso
      linarith
    · simp only [value, Bool.false_eq_true, ↓reduceIte, add_zero] at h
      have h₁ := value_lt lam β hlam hβ n v
      have h₂ := value_nonneg lam β hlam₀ hβ.le n u
      exfalso
      linarith
    · simp only [value, ↓reduceIte, add_left_inj] at h
      exact congrArg (fun w => (true, w)) (ih h)

private lemma word_affine (a b : ℝ ≃o ℝ) (lam β : ℝ)
    (ha : ∀ t : ℝ, a t = lam * t) (hb : ∀ t : ℝ, b t = t + β)
    (n : ℕ) (w : Digits n) (t : ℝ) :
    word a b n w t = lam ^ n * t + value lam β n w := by
  induction n generalizing t with
  | zero => simp [word, value]
  | succ n ih =>
    rcases w with ⟨i, w⟩
    cases i <;>
      simp only [word, value, Bool.false_eq_true, ↓reduceIte,
        RelIso.coe_mul, Function.comp_apply, RelIso.one_apply, ha, hb, ih] <;>
      rw [pow_succ] <;> ring

private lemma word_dominates {α : Type*} [LinearOrder α] (a b : α ≃o α)
    (hb : ∀ x, x ≤ b x) (n : ℕ) (w : Digits n) (x : α) :
    (a ^ n) x ≤ word a b n w x := by
  induction n generalizing x with
  | zero => exact le_rfl
  | succ n ih =>
    rcases w with ⟨i, w⟩
    rw [pow_succ]
    change (a ^ n) (a x) ≤ (word a b n w) ((if i then b else 1) (a x))
    cases i
    · exact ih w (a x)
    · exact ((a ^ n).monotone (hb (a x))).trans (ih w (b (a x)))

end DigitWords

namespace IntervalAction

private lemma pow_above {α : Type*} [LinearOrder α] (f : α ≃o α)
    (x : α) (hx : x ≤ f x) (n : ℕ) : x ≤ (f ^ n) x := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [pow_succ']
    exact hx.trans (f.monotone ih)

private lemma word_lower_bound (f k : ClosedUnitInterval ≃o ClosedUnitInterval)
    (p : ClosedUnitInterval) (hf : ∀ x, p ≤ x → x ≤ f x) (hk : ∀ x, x ≤ k x)
    (c d : ℝ) (hc : 0 ≤ c) (hd : 0 ≤ d) (hd₁ : d ≤ 1)
    (hcf : ∀ x y : ClosedUnitInterval, p ≤ x → x ≤ y →
      c * ((y : ℝ) - x) ≤ (f y : ℝ) - f x)
    (hdk : ∀ x y : ClosedUnitInterval, p ≤ x → x ≤ y →
      d * ((y : ℝ) - x) ≤ (k y : ℝ) - k x)
    (n : ℕ) (w : DigitWords.Digits n)
    (x y : ClosedUnitInterval) (hpx : p ≤ x) (hxy : x ≤ y) :
    (c * d) ^ n * ((y : ℝ) - x) ≤
      (DigitWords.word f k n w y : ℝ) - DigitWords.word f k n w x := by
  induction n generalizing x y with
  | zero => simp [DigitWords.word]
  | succ n ih =>
    rcases w with ⟨i, w⟩
    have hfx : p ≤ f x := hpx.trans (hf x hpx)
    have hxy' : f x ≤ f y := f.monotone hxy
    have hb : d * ((f y : ℝ) - f x) ≤
        ((if i then k else 1) (f y) : ℝ) - (if i then k else 1) (f x) := by
      cases i
      · exact (mul_le_mul_of_nonneg_right hd₁ (sub_nonneg.mpr hxy')).trans_eq
          (one_mul _)
      · exact hdk _ _ hfx hxy'
    have hkp : p ≤ (if i then k else 1) (f x) := by
      cases i
      · exact hfx
      · exact hfx.trans (hk _)
    have hkxy := (if i then k else 1).monotone hxy'
    calc
      (c * d) ^ (n + 1) * ((y : ℝ) - x) =
          (c * d) ^ n * (d * (c * ((y : ℝ) - x))) := by rw [pow_succ]; ring
      _ ≤ (c * d) ^ n * (d * ((f y : ℝ) - f x)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hcf x y hpx hxy) hd)
          (pow_nonneg (mul_nonneg hc hd) n)
      _ ≤ (c * d) ^ n * (((if i then k else 1) (f y) : ℝ) -
          (if i then k else 1) (f x)) :=
        mul_le_mul_of_nonneg_left hb (pow_nonneg (mul_nonneg hc hd) n)
      _ ≤ (DigitWords.word f k n w ((if i then k else 1) (f y)) : ℝ) -
          DigitWords.word f k n w ((if i then k else 1) (f x)) := ih w _ _ hkp hkxy
      _ = (DigitWords.word f k (n + 1) (i, w) y : ℝ) -
          DigitWords.word f k (n + 1) (i, w) x := rfl

private lemma inverse_pow_lower_bound (f : ClosedUnitInterval ≃o ClosedUnitInterval)
    (p : ClosedUnitInterval) (hp : p ≤ f p) (c : ℝ) (hc : 0 ≤ c)
    (hcf : ∀ x y : ClosedUnitInterval, p ≤ x → x ≤ y →
      c * ((y : ℝ) - x) ≤ (f⁻¹ y : ℝ) - f⁻¹ x)
    (n : ℕ) (x y : ClosedUnitInterval) (hpx : (f ^ n) p ≤ x) (hxy : x ≤ y) :
    c ^ n * ((y : ℝ) - x) ≤ ((f⁻¹ ^ n) y : ℝ) - (f⁻¹ ^ n) x := by
  induction n generalizing x y with
  | zero => simp
  | succ n ih =>
    have hpx' : (f ^ n) p ≤ f⁻¹ x := by
      have h := (f⁻¹).monotone hpx
      simpa only [pow_succ', RelIso.coe_mul, Function.comp_apply,
        RelIso.inv_apply_self] using h
    have hxp : p ≤ x := (pow_above f p hp (n + 1)).trans hpx
    calc
      c ^ (n + 1) * ((y : ℝ) - x) = c ^ n * (c * ((y : ℝ) - x)) := by
        rw [pow_succ, mul_assoc]
      _ ≤ c ^ n * ((f⁻¹ y : ℝ) - f⁻¹ x) :=
        mul_le_mul_of_nonneg_left (hcf x y hxp hxy) (pow_nonneg hc n)
      _ ≤ ((f⁻¹ ^ n) (f⁻¹ y) : ℝ) - (f⁻¹ ^ n) (f⁻¹ x) :=
        ih _ _ hpx' ((f⁻¹).monotone hxy)
      _ = ((f⁻¹ ^ (n + 1)) y : ℝ) - (f⁻¹ ^ (n + 1)) x := by
        rw [pow_succ]
        rfl

private lemma normalized_word_lower_bound (f k : ClosedUnitInterval ≃o ClosedUnitInterval)
    (p : ClosedUnitInterval) (hf : ∀ x, p ≤ x → x ≤ f x) (hk : ∀ x, x ≤ k x)
    (c d e : ℝ) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e) (hd₁ : d ≤ 1)
    (hcf : ∀ x y : ClosedUnitInterval, p ≤ x → x ≤ y →
      c * ((y : ℝ) - x) ≤ (f y : ℝ) - f x)
    (hdk : ∀ x y : ClosedUnitInterval, p ≤ x → x ≤ y →
      d * ((y : ℝ) - x) ≤ (k y : ℝ) - k x)
    (hef : ∀ x y : ClosedUnitInterval, p ≤ x → x ≤ y →
      e * ((y : ℝ) - x) ≤ (f⁻¹ y : ℝ) - f⁻¹ x)
    (n : ℕ) (w : DigitWords.Digits n)
    (x y : ClosedUnitInterval) (hpx : p ≤ x) (hxy : x ≤ y) :
    (c * d * e) ^ n * ((y : ℝ) - x) ≤
      ((f⁻¹ ^ n * DigitWords.word f k n w) y : ℝ) -
        (f⁻¹ ^ n * DigitWords.word f k n w) x := by
  have hw := word_lower_bound f k p hf hk c d hc hd hd₁ hcf hdk n w x y hpx hxy
  have hdom : (f ^ n) p ≤ DigitWords.word f k n w x :=
    ((f ^ n).monotone hpx).trans (DigitWords.word_dominates f k hk n w x)
  have hi := inverse_pow_lower_bound f p (hf p le_rfl) e he hef n
    (DigitWords.word f k n w x) (DigitWords.word f k n w y) hdom
    ((DigitWords.word f k n w).monotone hxy)
  calc
    (c * d * e) ^ n * ((y : ℝ) - x) =
        e ^ n * ((c * d) ^ n * ((y : ℝ) - x)) := by rw [mul_pow]; ring
    _ ≤ e ^ n * ((DigitWords.word f k n w y : ℝ) - DigitWords.word f k n w x) :=
      mul_le_mul_of_nonneg_left hw (pow_nonneg he n)
    _ ≤ ((f⁻¹ ^ n * DigitWords.word f k n w) y : ℝ) -
        (f⁻¹ ^ n * DigitWords.word f k n w) x := hi

private lemma semiconjugate_move_right {G : Type*} [Group G]
    (φ : G →* (ClosedUnitInterval ≃o ClosedUnitInterval)) (ψ : G →* (ℝ ≃o ℝ))
    (h : ℝ → ℝ) (hm : MonotoneOn h (Set.Ioo (0 : ℝ) 1))
    (heq : ∀ (g : G) (x : ClosedUnitInterval), 0 < (x : ℝ) → (x : ℝ) < 1 →
      h (φ g x : ℝ) = ψ g (h x))
    (g : G) (x : ClosedUnitInterval) (hx₀ : 0 < (x : ℝ)) (hx₁ : (x : ℝ) < 1)
    (hmove : h x < ψ g (h x)) : x < φ g x := by
  by_contra hn
  have hxg := orderIso_interior (φ g) x hx₀ hx₁
  have hle := hm hxg ⟨hx₀, hx₁⟩ (le_of_not_gt hn)
  rw [heq g x hx₀ hx₁] at hle
  exact hmove.not_ge hle

private lemma semiconjugate_cofinal {G : Type*} [Group G]
    (φ : G →* (ClosedUnitInterval ≃o ClosedUnitInterval)) (ψ : G →* (ℝ ≃o ℝ))
    (h : ℝ → ℝ) (_hm : MonotoneOn h (Set.Ioo (0 : ℝ) 1))
    (heq : ∀ (g : G) (x : ClosedUnitInterval), 0 < (x : ℝ) → (x : ℝ) < 1 →
      h (φ g x : ℝ) = ψ g (h x))
    (hirr : ∀ t : ℝ, ∃ g : G, ψ g t ≠ t) (t : ℝ) :
    ∃ p : ClosedUnitInterval, 0 < (p : ℝ) ∧ (p : ℝ) < 1 ∧ t < h p := by
  let p : ClosedUnitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  obtain ⟨g, hg⟩ := LineAction.orbit_cofinal ψ hirr (h p) t
  have hp₀ : 0 < (p : ℝ) := by norm_num [p]
  have hp₁ : (p : ℝ) < 1 := by norm_num [p]
  have hi := orderIso_interior (φ g) p hp₀ hp₁
  exact ⟨φ g p, hi.1, hi.2, by rwa [heq g p hp₀ hp₁]⟩

private lemma semiconjugate_gap_disjoint {G : Type*} [Group G]
    (φ : G →* (ClosedUnitInterval ≃o ClosedUnitInterval)) (ψ : G →* (ℝ ≃o ℝ))
    (h : ℝ → ℝ) (hm : MonotoneOn h (Set.Ioo (0 : ℝ) 1))
    (heq : ∀ (g : G) (x : ClosedUnitInterval), 0 < (x : ℝ) → (x : ℝ) < 1 →
      h (φ g x : ℝ) = ψ g (h x))
    (x y : ClosedUnitInterval) (hx₀ : 0 < (x : ℝ)) (hxy : x ≤ y)
    (hy₁ : (y : ℝ) < 1) (hh : h x = h y) (g k : G)
    (hgk : ψ g (h x) ≠ ψ k (h x)) :
    Disjoint (Set.Ioo (φ g x : ℝ) (φ g y : ℝ))
      (Set.Ioo (φ k x : ℝ) (φ k y : ℝ)) := by
  apply Set.disjoint_left.mpr
  intro z hz hz'
  have hx₁ : (x : ℝ) < 1 := (show (x : ℝ) ≤ y from hxy).trans_lt hy₁
  have hy₀ : 0 < (y : ℝ) := hx₀.trans_le hxy
  have hgx := orderIso_interior (φ g) x hx₀ hx₁
  have hgy := orderIso_interior (φ g) y hy₀ hy₁
  have hkx := orderIso_interior (φ k) x hx₀ hx₁
  have hky := orderIso_interior (φ k) y hy₀ hy₁
  have hzI : z ∈ Set.Ioo (0 : ℝ) 1 := ⟨hgx.1.trans hz.1, hz.2.trans hgy.2⟩
  have h₁ := hm hgx hzI hz.1.le
  have h₂ := hm hzI hgy hz.2.le
  have h₃ := hm hkx hzI hz'.1.le
  have h₄ := hm hzI hky hz'.2.le
  rw [heq g x hx₀ hx₁] at h₁
  rw [heq g y hy₀ hy₁, ← hh] at h₂
  rw [heq k x hx₀ hx₁] at h₃
  rw [heq k y hy₀ hy₁, ← hh] at h₄
  exact hgk ((le_antisymm h₁ h₂).trans (le_antisymm h₃ h₄).symm)

private lemma c1_affine_injective {G : Type*} [Group G]
    (φ : G →* (ClosedUnitInterval ≃o ClosedUnitInterval))
    (hC1 : ∀ g : G, ContDiffOn ℝ 1 (extend (φ g)) (Set.Icc (0 : ℝ) 1))
    (ψ : G →* (ℝ ≃o ℝ)) (hirr : ∀ t : ℝ, ∃ g : G, ψ g t ≠ t)
    (h : ℝ → ℝ) (hm : MonotoneOn h (Set.Ioo (0 : ℝ) 1))
    (heq : ∀ (g : G) (x : ClosedUnitInterval), 0 < (x : ℝ) → (x : ℝ) < 1 →
      h (φ g x : ℝ) = ψ g (h x))
    (a b : G) (lam β : ℝ) (hlam : 2 < lam) (hβ : 0 < β)
    (ha : ∀ t : ℝ, ψ a t = lam * t) (hb : ∀ t : ℝ, ψ b t = t + β)
    (hdb : endpointDerivative (φ b) = 1) :
    Set.InjOn h (Set.Ioo (0 : ℝ) 1) := by
  have hR : (4 / 5 : ℝ) < 1 := by norm_num
  have hR₀ : (0 : ℝ) < 4 / 5 := by norm_num
  let d := endpointDerivative (φ a)
  let e := endpointDerivative (φ a⁻¹)
  have hd : 0 < d := endpointDerivative_pos φ hC1 a
  have he : 0 < e := endpointDerivative_pos φ hC1 a⁻¹
  have hde : d * e = 1 := by
    have ht := endpointDerivative_mul (φ a) (φ a⁻¹) (hC1 a) (hC1 a⁻¹)
    rw [← φ.map_mul, mul_inv_cancel, φ.map_one, endpointDerivative_one] at ht
    exact ht.symm
  obtain ⟨σa, hσa₀, hσa₁, hσa⟩ := local_lower_length_bound (φ a) (hC1 a)
    ((4 / 5) * d) ((mul_lt_mul_of_pos_right hR hd).trans_eq (one_mul d))
  obtain ⟨σi, hσi₀, hσi₁, hσi⟩ := local_lower_length_bound (φ a⁻¹) (hC1 a⁻¹)
    ((4 / 5) * e) ((mul_lt_mul_of_pos_right hR he).trans_eq (one_mul e))
  obtain ⟨σb, hσb₀, hσb₁, hσb⟩ := local_lower_length_bound (φ b) (hC1 b)
    (4 / 5) (by rw [hdb]; exact hR)
  let σ := max σa (max σi σb)
  have hσ₀ : 0 < σ := hσa₀.trans_le (le_max_left _ _)
  have hσ₁ : σ < 1 := max_lt hσa₁ (max_lt hσi₁ hσb₁)
  let s : ClosedUnitInterval := ⟨σ, hσ₀.le, hσ₁.le⟩
  obtain ⟨p, hp₀, hp₁, hpH⟩ := semiconjugate_cofinal φ ψ h hm heq hirr (max 0 (h s))
  have hpσ : σ < (p : ℝ) := by
    by_contra hn
    have ht := hm ⟨hp₀, hp₁⟩ ⟨hσ₀, hσ₁⟩ (le_of_not_gt hn)
    exact (lt_of_le_of_lt (le_max_right _ _) hpH).not_ge ht
  have hpa : ∀ x : ClosedUnitInterval, p ≤ x → x ≤ φ a x := by
    intro x hpx
    rcases eq_or_lt_of_le x.property.2 with hx₁ | hx₁
    · have heq1 : x = ⟨1, zero_le_one, le_rfl⟩ := Subtype.ext hx₁
      rw [heq1, orderIso_right]
    · have hx₀ : 0 < (x : ℝ) := hp₀.trans_le hpx
      have hpos : 0 < h x :=
        (lt_of_le_of_lt (le_max_left _ _) hpH).trans_le (hm ⟨hp₀, hp₁⟩ ⟨hx₀, hx₁⟩ hpx)
      apply (semiconjugate_move_right φ ψ h hm heq a x hx₀ hx₁ ?_).le
      rw [ha]
      nlinarith
  have hpb : ∀ x : ClosedUnitInterval, x ≤ φ b x := by
    intro x
    rcases eq_or_lt_of_le x.property.1 with hx₀ | hx₀
    · have heq0 : x = ⟨0, le_rfl, zero_le_one⟩ := Subtype.ext hx₀.symm
      rw [heq0, orderIso_left]
    · rcases eq_or_lt_of_le x.property.2 with hx₁ | hx₁
      · have heq1 : x = ⟨1, zero_le_one, le_rfl⟩ := Subtype.ext hx₁
        rw [heq1, orderIso_right]
      · apply (semiconjugate_move_right φ ψ h hm heq b x hx₀ hx₁ ?_).le
        rw [hb]
        exact lt_add_of_pos_right _ hβ
  have hpack (x y : ClosedUnitInterval) (hpx : p ≤ x) (hxy : x < y) (hy₁ : (y : ℝ) < 1)
      (hh : h x = h y) : False := by
    have hx₀ : 0 < (x : ℝ) := hp₀.trans_le hpx
    have hc := mul_nonneg hR₀.le hd.le
    have hei := mul_nonneg hR₀.le he.le
    have hf' : ∀ u v : ClosedUnitInterval, p ≤ u → u ≤ v →
        ((4 / 5) * d) * ((v : ℝ) - u) ≤ (φ a v : ℝ) - φ a u := by
      intro u v hpu huv
      apply hσa u v _ huv
      exact (le_max_left σa (max σi σb)).trans_lt (hpσ.trans_le hpu)
    have hi' : ∀ u v : ClosedUnitInterval, p ≤ u → u ≤ v →
        ((4 / 5) * e) * ((v : ℝ) - u) ≤ ((φ a)⁻¹ v : ℝ) - (φ a)⁻¹ u := by
      intro u v hpu huv
      rw [← φ.map_inv]
      apply hσi u v _ huv
      exact ((le_max_left σi σb).trans (le_max_right σa _)).trans_lt (hpσ.trans_le hpu)
    have hb' : ∀ u v : ClosedUnitInterval, p ≤ u → u ≤ v →
        (4 / 5) * ((v : ℝ) - u) ≤ (φ b v : ℝ) - φ b u := by
      intro u v hpu huv
      apply hσb u v _ huv
      exact ((le_max_right σi σb).trans (le_max_right σa _)).trans_lt (hpσ.trans_le hpu)
    have hconst : ((4 / 5) * d) * (4 / 5) * ((4 / 5) * e) = (4 / 5 : ℝ) ^ 3 := by
      calc
        ((4 / 5) * d) * (4 / 5) * ((4 / 5) * e) = (4 / 5 : ℝ) ^ 3 * (d * e) := by ring
        _ = (4 / 5 : ℝ) ^ 3 := by rw [hde, mul_one]
    apply IntervalPacking.exponential_length_obstruction ((y : ℝ) - x)
      (2 * (4 / 5 : ℝ) ^ 3) (sub_pos.mpr (show (x : ℝ) < y from hxy)) (by norm_num)
    intro n
    let W (w : DigitWords.Digits n) : G := a⁻¹ ^ n * DigitWords.word a b n w
    have hwmap (w : DigitWords.Digits n) : φ (W w) =
        (φ a)⁻¹ ^ n * DigitWords.word (φ a) (φ b) n w := by
      simp [W, map_mul, map_pow, DigitWords.map_word]
    have hdW : Pairwise (fun w v : DigitWords.Digits n =>
        Disjoint (Set.Ioo (φ (W w) x : ℝ) (φ (W w) y : ℝ))
          (Set.Ioo (φ (W v) x : ℝ) (φ (W v) y : ℝ))) := by
      intro w v hwv
      apply semiconjugate_gap_disjoint φ ψ h hm heq x y hx₀ hxy.le hy₁ hh (W w) (W v)
      intro ht
      have hval : DigitWords.value lam β n w = DigitWords.value lam β n v := by
        simp only [W, map_mul, RelIso.coe_mul, Function.comp_apply,
          DigitWords.map_word] at ht
        have hword := (ψ (a⁻¹ ^ n)).injective ht
        rw [DigitWords.word_affine _ _ lam β ha hb,
          DigitWords.word_affine _ _ lam β ha hb] at hword
        exact add_left_cancel hword
      exact hwv (DigitWords.value_injective lam β hlam hβ n hval)
    have hlen (w : DigitWords.Digits n) :
        ((4 / 5 : ℝ) ^ 3) ^ n * ((y : ℝ) - x) ≤
          (φ (W w) y : ℝ) - φ (W w) x := by
      rw [hwmap, ← hconst]
      exact normalized_word_lower_bound (φ a) (φ b) p hpa hpb _ _ _ hc hR₀.le hei
        hR.le hf' hb' hi' n w x y hpx hxy.le
    have hbnd := IntervalPacking.finite_length_bound
      (fun w : DigitWords.Digits n => (φ (W w) x : ℝ)) (fun w => (φ (W w) y : ℝ))
      (fun _ => (φ _ x).property.1) (fun _ => (φ _ y).property.2)
      (fun _ => (φ _).monotone hxy.le) hdW
    have hs := (Finset.sum_le_sum (s := Finset.univ) (fun w _ => hlen w)).trans hbnd
    simp only [Finset.sum_const, Finset.card_univ, DigitWords.card_digits, nsmul_eq_mul,
      Nat.cast_pow, Nat.cast_ofNat] at hs
    calc
      ((y : ℝ) - x) * (2 * (4 / 5 : ℝ) ^ 3) ^ n =
          (2 : ℝ) ^ n * (((4 / 5 : ℝ) ^ 3) ^ n * ((y : ℝ) - x)) := by rw [mul_pow]; ring
      _ ≤ 1 := hs
  intro u hu v hv huv
  by_contra hne
  wlog hlt : u < v generalizing u v with hswap
  · exact hswap hv hu huv.symm (Ne.symm hne)
      (lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hne))
  let x : ClosedUnitInterval := ⟨u, hu.1.le, hu.2.le⟩
  let y : ClosedUnitInterval := ⟨v, hv.1.le, hv.2.le⟩
  obtain ⟨g, hg⟩ := LineAction.orbit_cofinal ψ hirr (h x) (h p)
  have hxg := orderIso_interior (φ g) x hu.1 hu.2
  have hyg := orderIso_interior (φ g) y hv.1 hv.2
  have hpg : p ≤ φ g x := by
    apply le_of_not_gt
    intro hlt'
    have ht := hm hxg ⟨hp₀, hp₁⟩ hlt'.le
    rw [heq g x hu.1 hu.2] at ht
    exact hg.not_ge ht
  exact hpack (φ g x) (φ g y) hpg ((φ g).strictMono hlt) hyg.2
    (by rw [heq g x hu.1 hu.2, heq g y hv.1 hv.2]; exact congrArg (ψ g) huv)

private lemma monotone_semiconjugacy_homeomorph {G : Type*} [Group G]
    (φ : G →* (ClosedUnitInterval ≃o ClosedUnitInterval)) (ψ : G →* (ℝ ≃o ℝ))
    (h : ℝ → ℝ) (hm : MonotoneOn h (Set.Ioo (0 : ℝ) 1))
    (heq : ∀ (g : G) (x : ClosedUnitInterval), 0 < (x : ℝ) → (x : ℝ) < 1 →
      h (φ g x : ℝ) = ψ g (h x))
    (hDense : ∀ t : ℝ, DenseRange (fun g : G => ψ g t))
    (hInj : Set.InjOn h (Set.Ioo (0 : ℝ) 1)) :
    ∃ e : OpenUnitInterval ≃ₜ ℝ, ∀ x : OpenUnitInterval, e x = h x := by
  let H (x : OpenUnitInterval) : ℝ := h x
  have hHm : Monotone H := fun x y hxy => hm x.property y.property hxy
  have hHi : Function.Injective H := by
    intro x y hxy
    exact Subtype.ext (hInj x.property y.property hxy)
  have hHs : StrictMono H := hHm.strictMono_of_injective hHi
  have hHd : DenseRange H := by
    let p : ClosedUnitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    apply (hDense (h p)).mono
    rintro t ⟨g, rfl⟩
    have hp₀ : 0 < (p : ℝ) := by norm_num [p]
    have hp₁ : (p : ℝ) < 1 := by norm_num [p]
    refine ⟨⟨(φ g p : ℝ), orderIso_interior (φ g) p hp₀ hp₁⟩, ?_⟩
    exact heq g p hp₀ hp₁
  have hHc : Continuous H := hHm.continuous_of_denseRange hHd
  have hHr : Function.Surjective H := by
    intro t
    obtain ⟨u, ⟨x, rfl⟩, _, hut⟩ := hHd.exists_between (show t - 1 < t by linarith)
    obtain ⟨v, ⟨y, rfl⟩, htv, _⟩ := hHd.exists_between (show t < t + 1 by linarith)
    have htI : t ∈ Set.Icc (H x) (H y) := ⟨hut.le, htv.le⟩
    let : PreconnectedSpace OpenUnitInterval := Subtype.preconnectedSpace isPreconnected_Ioo
    exact intermediate_value_univ x y hHc htI
  exact ⟨(hHs.orderIsoOfSurjective H hHr).toHomeomorph, fun _ => rfl⟩

private lemma c1_nonabelian_upgrade {G : Type*} [Group G]
    (φ : G →* (ClosedUnitInterval ≃o ClosedUnitInterval))
    (hC1 : ∀ g : G, ContDiffOn ℝ 1 (extend (φ g)) (Set.Icc (0 : ℝ) 1))
    (ψ : G →* (ℝ ≃o ℝ)) (hAff : ∀ g : G, AffineAction.IsAffine (ψ g))
    (_hirr : ∀ t : ℝ, ∃ g : G, ψ g t ≠ t)
    (h : ℝ → ℝ) (hm : MonotoneOn h (Set.Ioo (0 : ℝ) 1))
    (heq : ∀ (g : G) (x : ClosedUnitInterval), 0 < (x : ℝ) → (x : ℝ) < 1 →
      h (φ g x : ℝ) = ψ g (h x))
    (hn : ¬ ∀ g k : G, ψ g * ψ k = ψ k * ψ g) :
    ∃ e : OpenUnitInterval ≃ₜ ℝ, ∀ x : OpenUnitInterval, e x = h x := by
  obtain ⟨a, lam, t, hlam, ha⟩ := AffineAction.noncommuting_dilation ψ hAff hn
  obtain ⟨b, u, v, hbuv, β, hβ, hb⟩ := AffineAction.noncommuting_translation ψ hAff hn
  let C := OrderIso.subRight t
  let ψ' := (IntervalCoordinates.conjugate C).comp ψ
  let h' (x : ℝ) := h x - t
  have hψ' (g : G) (x : ℝ) : ψ' g x = ψ g (x + t) - t := rfl
  have ha' : ∀ x : ℝ, ψ' a x = lam * x := by
    intro x
    rw [hψ', ha]
    ring
  have hb' : ∀ x : ℝ, ψ' b x = x + β := by
    intro x
    rw [hψ', hb]
    ring
  have hD : ∀ x : ℝ, DenseRange (fun g : G => ψ' g x) :=
    AffineAction.dense_orbits ψ'
      (AffineAction.dense_translations ψ' a b lam β (lt_trans (by norm_num) hlam) hβ ha' hb')
  have hI : ∀ x : ℝ, ∃ g : G, ψ' g x ≠ x := by
    intro x
    refine ⟨b, ?_⟩
    rw [hb']
    exact (lt_add_of_pos_right x hβ).ne'
  have hm' : MonotoneOn h' (Set.Ioo (0 : ℝ) 1) := by
    intro x hx y hy hxy
    exact sub_le_sub_right (hm hx hy hxy) t
  have heq' : ∀ (g : G) (x : ClosedUnitInterval), 0 < (x : ℝ) → (x : ℝ) < 1 →
      h' (φ g x : ℝ) = ψ' g (h' x) := by
    intro g x hx₀ hx₁
    change h (φ g x : ℝ) - t = ψ g (h x - t + t) - t
    rw [sub_add_cancel, heq g x hx₀ hx₁]
  have hdb : endpointDerivative (φ b) = 1 := by
    rw [hbuv]
    exact endpointDerivative_commutator φ hC1 u v
  have hi := c1_affine_injective φ hC1 ψ' hI h' hm' heq' a b lam β hlam hβ ha' hb' hdb
  obtain ⟨e, he⟩ := monotone_semiconjugacy_homeomorph φ ψ' h' hm' heq' hD hi
  refine ⟨e.trans C.symm.toHomeomorph, fun x => ?_⟩
  change C.symm (e x) = h x
  rw [he]
  exact sub_add_cancel (h x) t

end IntervalAction

end SolvableAffineSemiconjugacy

namespace OrderIso

/-- Theorem A: an irreducible C¹ action of a finitely generated virtually solvable group
on the closed unit interval is semiconjugate on its interior to an irreducible affine action.
If the affine image is non-abelian, the same semiconjugacy is a homeomorphism.

Regularity is within `[0,1]`; applying it to inverse group elements gives C¹ inverses.
The semiconjugacy may have either orientation and is only constrained on `(0,1)`.
This is Theorem A of Brum, Matte Bon, Rivas and Triestino (arXiv:2209.00091v2). -/
public theorem exists_affine_semiconjugacy
    (G : Type*) [Group G] [Group.FG G]
    (hvirt : ∃ N : Subgroup G, N.Normal ∧ N.FiniteIndex ∧ Group.IsSolvable N)
    (φ : G →* ((Set.Icc (0 : ℝ) 1) ≃o (Set.Icc (0 : ℝ) 1)))
    (hC1 : ∀ g : G, ContDiffOn ℝ 1
      (fun x : ℝ => (φ g (Set.projIcc 0 1 zero_le_one x) : ℝ))
      (Set.Icc (0 : ℝ) 1))
    (hirr : ∀ x : (Set.Icc (0 : ℝ) 1), 0 < (x : ℝ) → (x : ℝ) < 1 →
      ∃ g : G, φ g x ≠ x) :
    ∃ ψ : G →* (ℝ ≃o ℝ),
      (∀ g : G, ∃ a b : ℝ, 0 < a ∧ ∀ x : ℝ, ψ g x = a * x + b) ∧
      (∀ x : ℝ, ∃ g : G, ψ g x ≠ x) ∧
      ∃ h : ℝ → ℝ,
        (MonotoneOn h (Set.Ioo (0 : ℝ) 1) ∨ AntitoneOn h (Set.Ioo (0 : ℝ) 1)) ∧
        (∀ (g : G) (x : (Set.Icc (0 : ℝ) 1)),
          0 < (x : ℝ) → (x : ℝ) < 1 → h (φ g x : ℝ) = ψ g (h x)) ∧
        ((¬ ∀ g k : G, ψ g * ψ k = ψ k * ψ g) →
          ∃ e : (Set.Ioo (0 : ℝ) 1) ≃ₜ ℝ, ∀ x : (Set.Ioo (0 : ℝ) 1), e x = h x) := by
  obtain ⟨ψ, hAff, hψirr, h, hm, he⟩ :=
    SolvableAffineSemiconjugacy.IntervalCoordinates.affine_semiconjugacy hvirt φ hC1 hirr
  refine ⟨ψ, hAff, hψirr, h, Or.inl hm, he, ?_⟩
  exact SolvableAffineSemiconjugacy.IntervalAction.c1_nonabelian_upgrade φ hC1 ψ hAff hψirr h hm he

end OrderIso
