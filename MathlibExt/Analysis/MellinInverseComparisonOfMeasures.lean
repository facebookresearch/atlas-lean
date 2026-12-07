/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.MellinInverseProductOfTransforms
public import MathlibExt.MeasureTheory.IntegralDecreasingConvexComparison
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Comparison of inverse Mellin transforms for comparable measures

Let `m ≥ 2`, `0 ≤ a < σ`, and let `μ_1, …, μ_r` and `μ'_1, …, μ'_r` be positive measures on
`(0, ∞)` integrating `t^{-σ}`, with `∫_0^x μ_j((0, t]) dt ≤ ∫_0^x μ'_j((0, t]) dt` for every `j`
and every `x ≥ 0`. Then the functions `J` and `J'` attached to them by the inverse Mellin
transform of a product of transforms satisfy `J(x) ≤ J'(x)` for every `x > 0`. This is Oesterlé's
Lemme 3 of §3.3.

## Proof

As in the exposé, the measures are replaced one index at a time. By Lemme 2 (the product formula),
`J(x)` is the real number `∫ I(x t_1 ⋯ t_r) dμ_1 ⋯ dμ_r`, the integral of a nonnegative function.
Splitting the product measure at the index `j` that changes and applying Tonelli's theorem, the
step reduces to `∫ I(y t) dμ_j(t) ≤ ∫ I(y t) dμ'_j(t)` for `y > 0`, which is the comparison of
integrals of decreasing convex functions applied to `t ↦ I(y t)`: it is nonnegative, nonincreasing
and convex (Lemme 1) and zero for `t ≥ 1/y`.

## Source

J. Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki
exposé 631, Astérisque 121–122 (1985), 309–323, §3.3, Lemme 3 and its proof (p. 316).
-/

@[expose] public section

namespace MetaMathlibExt

open Complex MeasureTheory Set
open scoped ComplexOrder ENNReal

namespace MellinInverseComparisonOfMeasures

-- A measure on `ℝ` whose restriction to `(0, ∞)` integrates `t^{-σ}` is σ-finite there.
private theorem sigmaFinite_restrict_Ioi {μ : Measure ℝ} {σ : ℝ}
    (hμ : IntegrableOn (fun t : ℝ => t ^ (-σ)) (Ioi 0) μ) : SigmaFinite (μ.restrict (Ioi 0)) := by
  set ν := μ.restrict (Ioi 0)
  set g : ℝ → ENNReal := fun t => ENNReal.ofReal (t ^ (-σ))
  have hg : Measurable g := (measurable_id.pow_const _).ennreal_ofReal
  have hpos : ∀ᵐ t ∂ν, 0 < t := ae_restrict_mem measurableSet_Ioi
  have : IsFiniteMeasure (ν.withDensity g) :=
    isFiniteMeasure_withDensity (Integrable.lintegral_lt_top hμ).ne
  have hne : ∀ᵐ t ∂ν, g t ≠ 0 ∧ g t ≠ ⊤ := hpos.mono fun t ht =>
    ⟨ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos ht _) |>.ne', ENNReal.ofReal_ne_top⟩
  have heq : (ν.withDensity g).withDensity g⁻¹ = ν := by
    rw [← withDensity_mul ν hg hg.inv]
    conv_rhs => rw [← withDensity_one (μ := ν)]
    refine withDensity_congr_ae (hne.mono fun t ht => ?_)
    simp [ENNReal.mul_inv_cancel ht.1 ht.2]
  have htop : ∀ᵐ t ∂(ν.withDensity g), g⁻¹ t ≠ ⊤ :=
    (withDensity_absolutelyContinuous ν g).ae_le
      (hne.mono fun t ht => by simpa using ht.1)
  rw [← heq]
  exact SigmaFinite.withDensity_of_ne_top htop

-- If `t^{-σ}` is integrable on `(0, ∞)` with `σ > 0`, the measure of each `(0, c]` is finite.
private theorem measure_Ioc_ne_top {μ : Measure ℝ} {σ : ℝ} (hσ : 0 < σ)
    (hμ : IntegrableOn (fun t : ℝ => t ^ (-σ)) (Ioi 0) μ) (c : ℝ) : μ (Ioc 0 c) ≠ ∞ := by
  rcases le_or_gt c 0 with hc | hc
  · rw [Ioc_eq_empty (not_lt.2 hc), measure_empty]; exact ENNReal.zero_ne_top
  have hlow : ∀ t ∈ Ioc 0 c, ENNReal.ofReal (c ^ (-σ)) ≤ ENNReal.ofReal (t ^ (-σ)) :=
    fun t ht => ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow_of_nonpos ht.1 ht.2 (neg_nonpos.2 hσ.le))
  have h1 : ENNReal.ofReal (c ^ (-σ)) * μ (Ioc 0 c) ≤
      ∫⁻ t in Ioi 0, ENNReal.ofReal (t ^ (-σ)) ∂μ := by
    rw [← setLIntegral_const]
    exact (setLIntegral_mono (by fun_prop) hlow).trans
      (lintegral_mono_set Ioc_subset_Ioi_self)
  have hpos : ENNReal.ofReal (c ^ (-σ)) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos hc _)).ne'
  intro htop
  rw [htop, ENNReal.mul_top hpos] at h1
  exact (Integrable.lintegral_lt_top hμ).ne (top_le_iff.1 h1)

-- The inverse Mellin transform of `(s - a)^{-m}` is a measurable function of `x`.
private theorem stronglyMeasurable_mellinInv {m : ℕ} {a σ : ℝ} :
    StronglyMeasurable (fun z : ℝ => mellinInv σ (fun s => ((s - a) ^ m)⁻¹) z) := by
  have h : StronglyMeasurable (fun p : ℝ × ℝ =>
      (p.1 : ℂ) ^ (-((σ : ℂ) + p.2 * I)) • (((σ : ℂ) + p.2 * I - a) ^ m)⁻¹) :=
    (by fun_prop : Measurable fun p : ℝ × ℝ =>
      (p.1 : ℂ) ^ (-((σ : ℂ) + p.2 * I)) • (((σ : ℂ) + p.2 * I - a) ^ m)⁻¹).stronglyMeasurable
  exact (h.integral_prod_right' (ν := volume)).const_smul (1 / (2 * Real.pi) : ℝ)

-- `|I(z)| ≤ C z^{-σ}` for `z > 0`, with `C = (1/2π) ∫ |σ + iy - a|^{-m} dy`.
private theorem norm_mellinInv_le {m : ℕ} {a σ z : ℝ} (hz : 0 < z) :
    ‖mellinInv σ (fun s => ((s - a) ^ m)⁻¹) z‖ ≤
      (1 / (2 * Real.pi)) * (∫ y : ℝ, ‖(((σ : ℂ) + y * I - a) ^ m)⁻¹‖) * z ^ (-σ) := by
  rw [mellinInv, norm_smul, Real.norm_of_nonneg (by positivity), mul_assoc]
  refine mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans (le_of_eq ?_))
    (by positivity)
  rw [← integral_mul_const]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos hz]
  simp [mul_comm]

end MellinInverseComparisonOfMeasures

open MellinInverseComparisonOfMeasures

/-- **Comparison of inverse Mellin transforms for comparable measures.** Let `m ≥ 2` be an
integer, let `0 ≤ a < σ`, and let `μ_1, …, μ_r` and `μ'_1, …, μ'_r` be positive measures on
`(0, ∞)` with `∫ t^{-σ} dμ_j(t) < ∞` and `∫ t^{-σ} dμ'_j(t) < ∞` for each `j`. Let `J` be the
function attached to `μ_1, …, μ_r` by the inverse Mellin transform of a product of transforms,
$$J(x) = \int_{\sigma-i\infty}^{\sigma+i\infty} \hat\mu_1(s)\cdots\hat\mu_r(s)\,x^{-s}(s-a)^{-m}
  \,\frac{ds}{2\pi i},$$
and `J'` the one attached in the same way to `μ'_1, …, μ'_r`. Suppose that for every `j` and every
`x ≥ 0`
$$\int_0^x \mu_j((0, t])\,dt \le \int_0^x \mu'_j((0, t])\,dt.$$
Then `J(x) ≤ J'(x)` for every `x > 0`.

Here the measures are measures `μ j`, `μ' j` on `ℝ` restricted to `Ioi 0`, `μ̂_j(s)` is
`∫ t in Ioi 0, (t : ℂ) ^ (-s) ∂μ j`, the integrals of the hypothesis are lower Lebesgue integrals
over `Ioc 0 x`, and `J(x) ≤ J'(x)` is the order of `ComplexOrder`, both values being real.

Source: J. Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki
exposé 631, Astérisque 121–122 (1985), 309–323, §3.3, Lemme 3 and its proof (p. 316). -/
theorem mellinInv_prod_transform_le_of_integrated_le {r m : ℕ} (hm : 2 ≤ m) {a σ : ℝ}
    (ha0 : 0 ≤ a) (ha : a < σ) (μ μ' : Fin r → Measure ℝ)
    (hμ : ∀ j, IntegrableOn (fun t : ℝ => t ^ (-σ)) (Ioi 0) (μ j))
    (hμ' : ∀ j, IntegrableOn (fun t : ℝ => t ^ (-σ)) (Ioi 0) (μ' j))
    (hle : ∀ j, ∀ x : ℝ, 0 ≤ x →
      ∫⁻ t in Ioc 0 x, μ j (Ioc 0 t) ≤ ∫⁻ t in Ioc 0 x, μ' j (Ioc 0 t))
    {x : ℝ} (hx : 0 < x) :
    mellinInv σ (fun s => (∏ j, ∫ t in Ioi 0, (t : ℂ) ^ (-s) ∂μ j) * ((s - a) ^ m)⁻¹) x ≤
      mellinInv σ (fun s => (∏ j, ∫ t in Ioi 0, (t : ℂ) ^ (-s) ∂μ' j) * ((s - a) ^ m)⁻¹) x := by
  have hσ : 0 < σ := ha0.trans_lt ha
  set Iv : ℝ → ℂ := fun z => mellinInv σ (fun s => ((s - a) ^ m)⁻¹) z with hIv
  obtain ⟨hInn, hIac⟩ := mellinInv_inv_sub_pow_nonneg_antitoneOn_convexOn hm ha
  obtain ⟨hIanti, hIconv⟩ := hIac ha0
  have hIreal : ∀ z : ℝ, 0 < z → Iv z = ((Iv z).re : ℂ) := fun z hz =>
    Complex.ext (by simp) (by simpa using (Complex.nonneg_iff.1 (hInn z hz)).2.symm)
  have hIre_nn : ∀ z : ℝ, 0 < z → 0 ≤ (Iv z).re := fun z hz =>
    (Complex.nonneg_iff.1 (hInn z hz)).1
  have hIzero : ∀ z : ℝ, 1 ≤ z → Iv z = 0 := fun z hz => mellinInv_inv_sub_pow_of_one_le hm ha hz
  have hIre_meas : Measurable fun z : ℝ => (Iv z).re :=
    Complex.measurable_re.comp stronglyMeasurable_mellinInv.measurable
  set C := (1 / (2 * Real.pi)) * (∫ y : ℝ, ‖(((σ : ℂ) + y * I - a) ^ m)⁻¹‖) with hC
  -- The lower integral `L ν` of `t ↦ Re I(x ∏ t_j)` for a family `ν`.
  set L : (Fin r → Measure ℝ) → ℝ≥0∞ := fun ν =>
    ∫⁻ t, ENNReal.ofReal ((Iv (x * ∏ j, t j)).re) ∂Measure.pi (fun j => (ν j).restrict (Ioi 0))
    with hL
  -- `J = L` (as a real number) and `L < ∞`, for families integrating `t^{-σ}`.
  have hJL : ∀ ν : Fin r → Measure ℝ, (∀ j, IntegrableOn (fun t : ℝ => t ^ (-σ)) (Ioi 0) (ν j)) →
      L ν ≠ ∞ ∧
        mellinInv σ (fun s => (∏ j, ∫ t in Ioi 0, (t : ℂ) ^ (-s) ∂ν j) * ((s - a) ^ m)⁻¹) x =
          (((L ν).toReal : ℝ) : ℂ) := by
    intro ν hν
    have : ∀ j, SigmaFinite ((ν j).restrict (Ioi 0)) := fun j => sigmaFinite_restrict_Ioi (hν j)
    have hposP : ∀ᵐ t ∂Measure.pi (fun j => (ν j).restrict (Ioi 0)), ∀ j, 0 < t j := by
      rw [ae_all_iff]
      exact fun j => Measure.tendsto_eval_ae_ae.eventually (ae_restrict_mem measurableSet_Ioi)
    have hmeas : Measurable fun t : Fin r → ℝ => (Iv (x * ∏ j, t j)).re :=
      hIre_meas.comp (by fun_prop)
    have hbound : Integrable (fun t : Fin r → ℝ => C * x ^ (-σ) * ∏ j, t j ^ (-σ))
        (Measure.pi fun j => (ν j).restrict (Ioi 0)) :=
      (Integrable.fintype_prod (f := fun _ t => t ^ (-σ)) fun j => hν j).const_mul _
    have hfin : L ν ≠ ∞ := by
      refine ne_top_of_le_ne_top (Integrable.lintegral_lt_top hbound).ne
        (lintegral_mono_ae (hposP.mono fun t ht => ENNReal.ofReal_le_ofReal ?_))
      have hprod : 0 < ∏ j, t j := Finset.prod_pos fun j _ => ht j
      refine (Complex.re_le_norm _).trans ((norm_mellinInv_le (mul_pos hx hprod)).trans
        (le_of_eq ?_))
      rw [Real.mul_rpow hx.le hprod.le, Real.finsetProd_rpow _ _ (fun j _ => (ht j).le)]
      ring
    refine ⟨hfin, ?_⟩
    rw [((mellinInv_prod_transform_inv_sub_pow hm ha ν hν).2.1 x hx).2]
    rw [integral_congr_ae (hposP.mono fun t ht =>
      hIreal _ (mul_pos hx (Finset.prod_pos fun j _ => ht j))), integral_complex_ofReal,
      integral_eq_lintegral_of_nonneg_ae (hposP.mono fun t ht =>
        hIre_nn _ (mul_pos hx (Finset.prod_pos fun j _ => ht j))) hmeas.aestronglyMeasurable]
  -- One index at a time.
  have hstep : ∀ ν ν' : Fin r → Measure ℝ, ∀ j : Fin r,
      (∀ i, IntegrableOn (fun t : ℝ => t ^ (-σ)) (Ioi 0) (ν i)) →
      (∀ i, IntegrableOn (fun t : ℝ => t ^ (-σ)) (Ioi 0) (ν' i)) →
      (∀ i, i ≠ j → ν' i = ν i) →
      (∀ y : ℝ, 0 ≤ y → ∫⁻ t in Ioc 0 y, ν j (Ioc 0 t) ≤ ∫⁻ t in Ioc 0 y, ν' j (Ioc 0 t)) →
      L ν ≤ L ν' := by
    intro ν ν' j hν hν' hsame hcmp
    obtain ⟨n, rfl⟩ : ∃ n, r = n + 1 := ⟨r - 1, by have := j.pos; omega⟩
    have : ∀ i, SigmaFinite ((ν i).restrict (Ioi 0)) := fun i => sigmaFinite_restrict_Ioi (hν i)
    have : ∀ i, SigmaFinite ((ν' i).restrict (Ioi 0)) := fun i => sigmaFinite_restrict_Ioi (hν' i)
    set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) j
    have hcomp : ∀ p : ℝ × (Fin n → ℝ),
        (Iv (x * ∏ i, (e.symm p) i)).re = (Iv ((x * ∏ i, p.2 i) * p.1)).re := by
      intro p
      congr 2
      simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply]
      rw [Fin.prod_univ_succAbove _ j, Fin.insertNth_apply_same]
      simp only [Fin.insertNth_apply_succAbove]
      ring
    have hsplit : ∀ ν₀ : Fin (n + 1) → Measure ℝ, (∀ i, SigmaFinite ((ν₀ i).restrict (Ioi 0))) →
        L ν₀ = ∫⁻ u, ∫⁻ t in Ioi 0, ENNReal.ofReal ((Iv ((x * ∏ i, u i) * t)).re) ∂ν₀ j
          ∂Measure.pi (fun i => (ν₀ (j.succAbove i)).restrict (Ioi 0)) := by
      intro ν₀ hν₀
      have hmp := measurePreserving_piFinSuccAbove (fun i => (ν₀ i).restrict (Ioi 0)) j
      simp only [hL]
      rw [← (hmp.symm e).lintegral_comp_emb e.symm.measurableEmbedding]
      simp only [hcomp]
      exact lintegral_prod_symm _ ((hIre_meas.comp (by fun_prop)).ennreal_ofReal.aemeasurable)
    rw [hsplit ν (fun i => inferInstance), hsplit ν' (fun i => inferInstance)]
    have hothers : (fun i => (ν' (j.succAbove i)).restrict (Ioi 0)) =
        fun i => (ν (j.succAbove i)).restrict (Ioi 0) := by
      funext i
      rw [hsame _ (Fin.succAbove_ne j i)]
    rw [hothers]
    have hposU : ∀ᵐ u ∂Measure.pi (fun i => (ν (j.succAbove i)).restrict (Ioi 0)),
        ∀ i, 0 < u i := by
      rw [ae_all_iff]
      exact fun i => Measure.tendsto_eval_ae_ae.eventually (ae_restrict_mem measurableSet_Ioi)
    refine lintegral_mono_ae (hposU.mono fun u hu => ?_)
    set y := x * ∏ i, u i
    have hy : 0 < y := mul_pos hx (Finset.prod_pos fun i _ => hu i)
    have hconvy : ConvexOn ℝ (Ioi 0) (fun t : ℝ => (Iv (y * t)).re) := by
      have h := hIconv.comp_linearMap (LinearMap.lsmul ℝ ℝ y)
      have hpre : (LinearMap.lsmul ℝ ℝ y) ⁻¹' Ioi 0 = Ioi 0 := by
        ext t; simp [mul_pos_iff_of_pos_left hy]
      rw [hpre] at h
      exact h.congr fun t _ => rfl
    have hantiy : AntitoneOn (fun t : ℝ => (Iv (y * t)).re) (Ioi 0) := fun s hs t ht hst =>
      hIanti (mul_pos hy hs) (mul_pos hy ht) (mul_le_mul_of_nonneg_left hst hy.le)
    have hzeroy : ∀ t : ℝ, 1 / y ≤ t → (Iv (y * t)).re = 0 := fun t ht => by
      rw [hIzero (y * t) (by rw [div_le_iff₀ hy] at ht; linarith [ht, mul_comm t y])]
      simp
    exact (lintegral_le_of_antitoneOn_convexOn (measure_Ioc_ne_top hσ (hν j))
      (measure_Ioc_ne_top hσ (hν' j)) hcmp hconvy hantiy (by positivity) hzeroy).2
  -- Telescoping: replace `μ` by `μ'` on the indices `< k`.
  set ν : ℕ → Fin r → Measure ℝ := fun k i => if (i : ℕ) < k then μ' i else μ i with hν
  have hνint : ∀ k i, IntegrableOn (fun t : ℝ => t ^ (-σ)) (Ioi 0) (ν k i) := fun k i => by
    simp only [hν]; split_ifs; exacts [hμ' i, hμ i]
  have hmono : Monotone fun k => L (ν k) := by
    refine monotone_nat_of_le_succ fun k => ?_
    by_cases hk : k < r
    · refine hstep (ν k) (ν (k + 1)) ⟨k, hk⟩ (hνint k) (hνint (k + 1)) (fun i hi => ?_)
        (fun y hy => ?_)
      · have : (i : ℕ) ≠ k := fun h => hi (Fin.ext h)
        simp only [hν]
        by_cases h : (i : ℕ) < k
        · simp [h, Nat.lt_succ_of_lt h]
        · have h' : ¬ (i : ℕ) < k + 1 := by omega
          simp [h, h']
      · simp only [hν, lt_irrefl, Nat.lt_succ_self, ↓reduceIte]
        exact hle ⟨k, hk⟩ y hy
    · have : ν (k + 1) = ν k := by
        funext i
        have h1 : (i : ℕ) < k := lt_of_lt_of_le i.2 (not_lt.1 hk)
        have h2 : (i : ℕ) < k + 1 := Nat.lt_succ_of_lt h1
        simp [hν, h1, h2]
      rw [this]
  have h0 : ν 0 = μ := by funext i; simp [hν]
  have hr : ν r = μ' := by funext i; simp [hν, i.2]
  have hLle : L μ ≤ L μ' := by
    simpa only [h0, hr] using hmono (Nat.zero_le r)
  obtain ⟨-, hJμ⟩ := hJL μ hμ
  obtain ⟨hfin', hJμ'⟩ := hJL μ' hμ'
  rw [hJμ, hJμ']
  exact Complex.real_le_real.2 (ENNReal.toReal_mono hfin' hLle)

end MetaMathlibExt
