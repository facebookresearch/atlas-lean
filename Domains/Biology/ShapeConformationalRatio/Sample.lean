/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ShapeConformationalRatio.Shape
public import Domains.Biology.ShapeConformationalRatio.Block

/-! # Fisher information of independent samples -/

@[expose] public section

namespace WantedExt.Biology.ShapeConformationalRatioWanted

open MeasureTheory ProbabilityTheory Filter Topology
open MathlibExt.Probability.Statistics.FisherInformation

noncomputable def information (p : ℝ) : ℝ := fisherInformation volume shapeDensity p

abbrev Sample (k ℓ : ℕ) := (Fin k → ℝ) × (Fin ℓ → ℝ)

noncomputable def sampleReference (k ℓ : ℕ) : Measure (Sample k ℓ) :=
  (Measure.pi fun _ : Fin k => (volume : Measure ℝ)).prod
    (Measure.pi fun _ : Fin ℓ => (volume : Measure ℝ))

/-- The product `(∏ i, shapeDensity p (x.1 i)) * ∏ j, shapeDensity (1 - p) (x.2 j)` over
`k + ℓ` reactivities: the first group (`k` positions) is unpaired in structure A, the
second (`ℓ` positions) is unpaired in structure B. -/
noncomputable def sampleDensity (k ℓ : ℕ) (p : ℝ) (x : Sample k ℓ) : ℝ :=
  (∏ i : Fin k, shapeDensity p (x.1 i)) *
    ∏ j : Fin ℓ, shapeDensity (1 - p) (x.2 j)

end WantedExt.Biology.ShapeConformationalRatioWanted

namespace Domains.Biology.ShapeConformationalRatio

open MeasureTheory ProbabilityTheory Filter Topology
open WantedExt.Biology.ShapeConformationalRatioWanted
open Domains.Biology.ShapeConformationalRatio.GevCore
open MathlibExt.Probability.Statistics.FisherInformation

/- The derivative in `q` of the single-coordinate density, at `q ∈ (0, 1)`. -/
theorem hasDerivAt_shapeDensity {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (x : ℝ) :
    HasDerivAt (fun q => shapeDensity q x)
      (fam' (1.46797 : ℝ) 0.762581 0.0492536 0.0395857 p x) p := by
  have h := (hasDerivAt_family (lam := (1.46797 : ℝ)) (ξ := 0.762581) (σ := 0.0492536)
    (μ := 0.0395857) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp.2 x).2
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hp.1 hp.2] with q hq
  exact shapeDensity_eq_fam hq x

theorem deriv_shapeDensity {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (x : ℝ) :
    deriv (fun q => shapeDensity q x) p =
      fam' (1.46797 : ℝ) 0.762581 0.0492536 0.0395857 p x :=
  (hasDerivAt_shapeDensity hp x).deriv

/- Where the density vanishes, so does its derivative. -/
theorem deriv_shapeDensity_eq_zero {p x : ℝ} (h : shapeDensity p x = 0) :
    deriv (fun q => shapeDensity q x) p = 0 := by
  have : IsLocalMin (fun q => shapeDensity q x) p :=
    Eventually.of_forall fun q => by simp only; rw [h]; exact shapeDensity_nonneg q x
  exact this.deriv_eq_zero

/- The score of the single-coordinate density. -/
noncomputable def score (p x : ℝ) : ℝ := deriv (fun q => shapeDensity q x) p / shapeDensity p x

theorem shapeDensity_mul_score (p x : ℝ) :
    shapeDensity p x * score p x = deriv (fun q => shapeDensity q x) p := by
  unfold score
  by_cases h : shapeDensity p x = 0
  · simp [h, deriv_shapeDensity_eq_zero h]
  · field_simp

theorem shapeDensity_mul_score_sq (p x : ℝ) :
    shapeDensity p x * score p x ^ 2 =
      deriv (fun q => shapeDensity q x) p ^ 2 / shapeDensity p x := by
  unfold score
  by_cases h : shapeDensity p x = 0
  · simp [h]
  · field_simp

theorem integrable_deriv_shapeDensity {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    Integrable (fun x => deriv (fun q => shapeDensity q x) p) := by
  have h := (integrable_family_prod (lam := (1.46797 : ℝ)) (ξ := 0.762581) (σ := 0.0492536)
    (μ := 0.0395857) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hp.2).integral_prod_left
  refine h.congr (Eventually.of_forall fun x => ?_)
  simp only
  rw [deriv_shapeDensity hp x]; rfl

theorem integral_deriv_shapeDensity {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    ∫ x, deriv (fun q => shapeDensity q x) p = 0 := by
  have h := integral_family_deriv (lam := (1.46797 : ℝ)) (ξ := 0.762581) (σ := 0.0492536)
    (μ := 0.0395857) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp.2
  simp_rw [deriv_shapeDensity hp]
  exact h

theorem integrable_fisher_shape {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    Integrable (fun x => deriv (fun q => shapeDensity q x) p ^ 2 / shapeDensity p x) := by
  have h := integrable_fisher (lam := (1.46797 : ℝ)) (ξ := 0.762581) (σ := 0.0492536)
    (μ := 0.0395857) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp.2
  refine h.congr (Eventually.of_forall fun x => ?_)
  simp only
  rw [deriv_shapeDensity hp x, shapeDensity_eq_fam hp x]

theorem block_data {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    Block.Data (shapeDensity p) (score p) where
  int0 := integrable_shapeDensity hp
  one := integral_shapeDensity hp
  int1 := by
    simp_rw [shapeDensity_mul_score]; exact integrable_deriv_shapeDensity hp
  mean := by
    simp_rw [shapeDensity_mul_score]; exact integral_deriv_shapeDensity hp
  int2 := by
    simp_rw [shapeDensity_mul_score_sq]; exact integrable_fisher_shape hp

theorem integral_score_sq {p : ℝ} :
    ∫ y, shapeDensity p y * score p y ^ 2 = information p := by
  unfold information fisherInformation
  simp_rw [shapeDensity_mul_score_sq]


theorem prod_deriv_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (φ φ' : ι → ℝ)
    (h : ∏ i, φ i ≠ 0) :
    ∑ i, (∏ j ∈ Finset.univ.erase i, φ j) * φ' i = (∏ i, φ i) * ∑ i, φ' i / φ i := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : φ i ≠ 0 := (Finset.prod_ne_zero_iff.1 h) i (Finset.mem_univ i)
  have e : (∏ j ∈ Finset.univ.erase i, φ j) * φ i = ∏ j, φ j := Finset.prod_erase_mul _ _
      (Finset.mem_univ i)
  rw [← e]; field_simp

theorem hasDerivAt_sampleDensity {k ℓ : ℕ} {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (x : Sample k ℓ) :
    HasDerivAt (fun q => sampleDensity k ℓ q x)
      ((∑ i : Fin k, (∏ j ∈ Finset.univ.erase i, shapeDensity p (x.1 j)) *
          deriv (fun q => shapeDensity q (x.1 i)) p) * ∏ j : Fin ℓ, shapeDensity (1 - p) (x.2 j) +
        (∏ i : Fin k, shapeDensity p (x.1 i)) *
          ∑ j : Fin ℓ, (∏ m ∈ Finset.univ.erase j, shapeDensity (1 - p) (x.2 m)) *
            (-deriv (fun q => shapeDensity q (x.2 j)) (1 - p))) p := by
  have hp' : (1 - p) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hp.2], by linarith [hp.1]⟩
  have h1 : HasDerivAt (fun q => ∏ i : Fin k, shapeDensity q (x.1 i))
      (∑ i : Fin k, (∏ j ∈ Finset.univ.erase i, shapeDensity p (x.1 j)) •
        deriv (fun q => shapeDensity q (x.1 i)) p) p :=
    HasDerivAt.fun_finsetProd (u := Finset.univ) (f := fun i q => shapeDensity q (x.1 i))
      (f' := fun i => deriv (fun q => shapeDensity q (x.1 i)) p)
      fun i _ => (hasDerivAt_shapeDensity hp (x.1 i)).differentiableAt.hasDerivAt
  have h2 : HasDerivAt (fun q => ∏ j : Fin ℓ, shapeDensity (1 - q) (x.2 j))
      (∑ j : Fin ℓ, (∏ m ∈ Finset.univ.erase j, shapeDensity (1 - p) (x.2 m)) •
        (-deriv (fun q => shapeDensity q (x.2 j)) (1 - p))) p := by
    refine HasDerivAt.fun_finsetProd (u := Finset.univ)
      (f := fun j q => shapeDensity (1 - q) (x.2 j))
      (f' := fun j => -deriv (fun q => shapeDensity q (x.2 j)) (1 - p)) fun j _ => ?_
    have hd := (hasDerivAt_shapeDensity hp' (x.2 j)).differentiableAt.hasDerivAt
    have h3 : HasDerivAt (fun q => shapeDensity (1 - q) (x.2 j))
        (deriv (fun q => shapeDensity q (x.2 j)) (1 - p) * (-1)) p :=
      hd.comp p ((hasDerivAt_id p).const_sub 1)
    convert h3 using 1
    ring
  exact h1.mul h2


theorem sample_integrand {k ℓ : ℕ} {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (x : Sample k ℓ) :
    deriv (fun q => sampleDensity k ℓ q x) p ^ 2 / sampleDensity k ℓ p x =
      (∏ i : Fin k, shapeDensity p (x.1 i)) * (∏ j : Fin ℓ, shapeDensity (1 - p) (x.2 j)) *
        ((∑ i : Fin k, score p (x.1 i)) + ∑ j : Fin ℓ, -score (1 - p) (x.2 j)) ^ 2 := by
  rw [(hasDerivAt_sampleDensity hp x).deriv]
  unfold sampleDensity
  by_cases h1 : ∏ i : Fin k, shapeDensity p (x.1 i) = 0
  · simp [h1]
  by_cases h2 : ∏ j : Fin ℓ, shapeDensity (1 - p) (x.2 j) = 0
  · simp [h2]
  have e1 := prod_deriv_sum (fun i : Fin k => shapeDensity p (x.1 i))
    (fun i => deriv (fun q => shapeDensity q (x.1 i)) p) h1
  have e2 := prod_deriv_sum (fun j : Fin ℓ => shapeDensity (1 - p) (x.2 j))
    (fun j => -deriv (fun q => shapeDensity q (x.2 j)) (1 - p)) h2
  rw [e1, e2]
  have s1 : (∑ i : Fin k, deriv (fun q => shapeDensity q (x.1 i)) p / shapeDensity p (x.1 i)) =
      ∑ i : Fin k, score p (x.1 i) := rfl
  have s2 : (∑ j : Fin ℓ, -deriv (fun q => shapeDensity q (x.2 j)) (1 - p) /
      shapeDensity (1 - p) (x.2 j)) = ∑ j : Fin ℓ, -score (1 - p) (x.2 j) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold score; rw [neg_div]
  rw [s1, s2, div_eq_iff (mul_ne_zero h1 h2)]
  ring


theorem fisherInformation_sample {k ℓ : ℕ} {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    fisherInformation (sampleReference k ℓ) (sampleDensity k ℓ) p =
      k * information p + ℓ * information (1 - p) := by
  have hp' : (1 - p) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hp.2], by linarith [hp.1]⟩
  have d1 := block_data hp
  have d2 : Block.Data (shapeDensity (1 - p)) (fun y => -score (1 - p) y) := (block_data hp').neg
  have c2 : ∫ y, shapeDensity (1 - p) y * (-score (1 - p) y) ^ 2 = information (1 - p) := by
    simp_rw [neg_sq]; exact integral_score_sq
  have c1 := integral_score_sq (p := p)
  unfold fisherInformation
  simp_rw [sample_integrand hp]
  obtain ⟨P1, hP1⟩ : ∃ P1 : (Fin k → ℝ) → ℝ, P1 = fun u => ∏ i, shapeDensity p (u i) := ⟨_, rfl⟩
  obtain ⟨P2, hP2⟩ : ∃ P2 : (Fin ℓ → ℝ) → ℝ, P2 = fun u => ∏ j, shapeDensity (1 - p) (u j) :=
    ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : (Fin k → ℝ) → ℝ, A = fun u => ∑ i, score p (u i) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : (Fin ℓ → ℝ) → ℝ, B = fun u => ∑ j, -score (1 - p) (u j) := ⟨_, rfl⟩
  have iP1 : Integrable P1 := by rw [hP1]; exact Block.integrable_P d1
  have iP2 : Integrable P2 := by rw [hP2]; exact Block.integrable_P d2
  have iPA : Integrable (fun u => P1 u * A u) := by
    rw [hP1, hA]; exact Block.integrable_PA d1
  have iPB : Integrable (fun u => P2 u * B u) := by
    rw [hP2, hB]; exact Block.integrable_PA d2
  have iPA2 : Integrable (fun u => P1 u * A u ^ 2) := by
    rw [hP1, hA]; exact Block.integrable_PA2 (n := k) d1
  have iPB2 : Integrable (fun u => P2 u * B u ^ 2) := by
    have h := Block.integrable_PA2 (n := ℓ) d2
    rw [hP2, hB]; exact h
  have e : (fun x : Sample k ℓ => (∏ i : Fin k, shapeDensity p (x.1 i)) *
        (∏ j : Fin ℓ, shapeDensity (1 - p) (x.2 j)) *
        ((∑ i : Fin k, score p (x.1 i)) + ∑ j : Fin ℓ, -score (1 - p) (x.2 j)) ^ 2) =
      fun x => (P1 x.1 * A x.1 ^ 2) * P2 x.2 + 2 * ((P1 x.1 * A x.1) * (P2 x.2 * B x.2)) +
        P1 x.1 * (P2 x.2 * B x.2 ^ 2) := by
    funext x; rw [hP1, hP2, hA, hB]; ring
  rw [e]
  have hv : sampleReference k ℓ =
      (volume : Measure (Fin k → ℝ)).prod (volume : Measure (Fin ℓ → ℝ)) := rfl
  rw [hv]
  have i1 := iPA2.mul_prod iP2
  have i2 := (iPA.mul_prod iPB).const_mul 2
  have i3 := iP1.mul_prod iPB2
  have i12 : Integrable (fun x : Sample k ℓ => (P1 x.1 * A x.1 ^ 2) * P2 x.2 +
      2 * ((P1 x.1 * A x.1) * (P2 x.2 * B x.2)))
      ((volume : Measure (Fin k → ℝ)).prod (volume : Measure (Fin ℓ → ℝ))) := i1.add i2
  rw [integral_add i12 i3, integral_add i1 i2, integral_const_mul]
  have q1 := integral_prod_mul (μ := (volume : Measure (Fin k → ℝ)))
    (ν := (volume : Measure (Fin ℓ → ℝ))) (fun u => P1 u * A u ^ 2) P2
  have q2 := integral_prod_mul (μ := (volume : Measure (Fin k → ℝ)))
    (ν := (volume : Measure (Fin ℓ → ℝ))) (fun u => P1 u * A u) (fun u => P2 u * B u)
  have q3 := integral_prod_mul (μ := (volume : Measure (Fin k → ℝ)))
    (ν := (volume : Measure (Fin ℓ → ℝ))) P1 (fun u => P2 u * B u ^ 2)
  rw [q1, q2, q3]
  have m1 : ∫ u, P1 u * A u ^ 2 = k * information p := by
    have := Block.integral_PA2 (n := k) d1
    rw [hP1, hA]
    simpa [c1] using this
  have m2 : ∫ u, P2 u * B u ^ 2 = ℓ * information (1 - p) := by
    have := Block.integral_PA2 (n := ℓ) d2
    rw [hP2, hB]
    simpa [integral_score_sq] using this
  have m3 : ∫ u, P1 u * A u = 0 := by rw [hP1, hA]; exact Block.integral_PA (n := k) d1
  have m4 : ∫ u, P2 u * B u = 0 := by rw [hP2, hB]; exact Block.integral_PA (n := ℓ) d2
  have n1 : ∫ u, P1 u = 1 := by rw [hP1]; exact Block.integral_P (n := k) d1
  have n2 : ∫ u, P2 u = 1 := by rw [hP2]; exact Block.integral_P (n := ℓ) d2
  rw [m1, m2, m3, m4, n1, n2]
  ring

end Domains.Biology.ShapeConformationalRatio
