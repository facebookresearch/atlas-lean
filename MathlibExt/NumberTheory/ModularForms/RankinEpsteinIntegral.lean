/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.RankinEpsteinBound
public import MathlibExt.NumberTheory.ModularForms.PeterssonProperties
public import Mathlib.Analysis.Complex.Liouville

/-!
# The Rankin–Epstein integrals

For cusp forms `f, g` of weight `k` on `Γ₀(N)` and `d ∣ N`, the integral over the fundamental
set of `Γ₀(N)` of `f(z) · conj (g(z)) · (Im z)ᵏ · Λ₀(Nz/d, s)` converges for every `s`, is an
entire function of `s`, and is bounded on vertical strips
(`MetaMathlibExt.rankinEpsteinIntegral_properties`).
-/

@[expose] public section

open UpperHalfPlane Filter MeasureTheory
open scoped MatrixGroups Real Topology Pointwise

namespace MetaMathlibExt

-- The Rankin–Epstein integrand.
noncomputable def rankinEpsteinIntegrand (N : ℕ) (k : ℤ) (f g : ℍ → ℂ) (d : ℕ) (s : ℂ) (z : ℍ) :
    ℂ :=
  f z * starRingEnd ℂ (g z) * ((z.im : ℝ) : ℂ) ^ k * binaryThetaΛ₀ ((N : ℂ) * z / d) s

lemma im_natCast_mul_div_pos {N d : ℕ} (hN : 0 < N) (hd : 0 < d) (z : ℍ) :
    0 < ((N : ℂ) * z / d).im := by
  rw [Complex.div_natCast_im]
  simp only [Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul, add_zero,
    UpperHalfPlane.coe_im]
  exact div_pos (mul_pos (by exact_mod_cast hN) z.im_pos) (by exact_mod_cast hd)

lemma continuous_rankinEpsteinIntegrand {N : ℕ} (hN : 0 < N) {k : ℤ} {f g : ℍ → ℂ}
    (hf : Continuous f) (hg : Continuous g) {d : ℕ} (hd : 0 < d) (s : ℂ) :
    Continuous (rankinEpsteinIntegrand N k f g d s) := by
  have hΛ : Continuous fun z : ℍ => binaryThetaΛ₀ ((N : ℂ) * z / d) s :=
    (continuousOn_binaryThetaΛ₀ s).comp_continuous
      ((continuous_const.mul UpperHalfPlane.continuous_coe).div_const _)
      (fun z => im_natCast_mul_div_pos hN hd z)
  exact ((hf.mul (Complex.continuous_conj.comp hg)).mul
    ((Complex.continuous_ofReal.comp UpperHalfPlane.continuous_im).zpow₀ k
      fun z => Or.inl (Complex.ofReal_ne_zero.2 z.im_pos.ne'))).mul hΛ

lemma differentiable_rankinEpsteinIntegrand {N : ℕ} (hN : 0 < N) {k : ℤ}
    (f g : ℍ → ℂ) {d : ℕ} (hd : 0 < d) (z : ℍ) :
    Differentiable ℂ fun s => rankinEpsteinIntegrand N k f g d s z := by
  have h : Differentiable ℂ fun s => binaryThetaΛ₀ ((N : ℂ) * z / d) s :=
    (binaryThetaFEPair _ (im_natCast_mul_div_pos hN hd z)).differentiable_Λ₀
  exact h.const_mul _

-- The integrand is bounded on a strip.
lemma exists_norm_rankinEpsteinIntegrand_le {N : ℕ} (hN : 0 < N) {k : ℤ}
    (f g : CuspForm (CongruenceSubgroup.Gamma1 N) k)
    (hinv : ∀ γ ∈ CongruenceSubgroup.Gamma0 N, ∀ z : ℍ,
      ‖petersson k f g (γ • z)‖ = ‖petersson k f g z‖) {d : ℕ} (hd : d ∣ N) (σ₀ σ₁ : ℝ) :
    ∃ K : ℝ, ∀ s : ℂ, σ₀ ≤ s.re → s.re ≤ σ₁ → ∀ z : ℍ,
      ‖rankinEpsteinIntegrand N k f g d s z‖ ≤ K :=
  exists_norm_mul_binaryThetaΛ₀_le_of_gamma1 hN f g hinv hd σ₀ σ₁

/-- **The Rankin–Epstein integrals.** Let `N ≥ 1`, let `f, g` be cusp forms of weight `k` on
`Γ₁(N)` with `|f ḡ yᵏ|` invariant under `Γ₀(N)` (as for cusp forms on `Γ₀(N)`, or of type
`(k, ε)`), let `d ∣ N`, let `Λ₀(w, s)` (`binaryThetaΛ₀`) be the entire part
`Λ(w, s) + 1/s - 1/(s - 1)` of the completed Epstein zeta function of `Q_w`, and let `D` be the
fundamental set of `Γ₀(N)` (`gammaFundamentalSet`). Then
$$I_d(s) = \int_D f(z)\, \overline{g(z)}\, (\operatorname{Im} z)^k\, \Lambda_0(Nz/d, s)
  \, d\mu(z)$$
converges absolutely for every `s ∈ ℂ`, `I_d` is an entire function of `s`, and `I_d` is bounded
on every vertical strip `σ₀ ≤ Re s ≤ σ₁`.

The integrand (`rankinEpsteinIntegrand`) is continuous in `z` (`continuousOn_binaryThetaΛ₀`) and
bounded on the upper half-plane uniformly for `s` in a strip
(`exists_norm_mul_binaryThetaΛ₀_le`), and `D` has finite volume
(`CuspForm.volume_gammaFundamentalSet_ne_top`); this gives integrability and the strip bound.
For holomorphy, `s ↦ Λ₀(w, s)` is entire (`WeakFEPair.differentiable_Λ₀`); by Cauchy's estimate
on circles of radius `1`, the `s`-derivative of the integrand is bounded by the bound on a strip
of width `4`, and differentiation under the integral sign
(`hasDerivAt_integral_of_dominated_loc_of_deriv_le`) applies.

Source: A. P. Ogg, *On a convolution of L-series*, Invent. Math. 7 (1969), 297–312, §2, p. 304
(cited, not read); the proof here is worked out from the bounds above. -/
theorem rankinEpsteinIntegral_properties_of_gamma1 {N : ℕ} (hN : 0 < N) {k : ℤ}
    (f g : CuspForm (CongruenceSubgroup.Gamma1 N) k)
    (hinv : ∀ γ ∈ CongruenceSubgroup.Gamma0 N, ∀ z : ℍ,
      ‖petersson k f g (γ • z)‖ = ‖petersson k f g z‖) {d : ℕ} (hd : d ∣ N) :
    (∀ s : ℂ, IntegrableOn (rankinEpsteinIntegrand N k f g d s)
      (gammaFundamentalSet (CongruenceSubgroup.Gamma0 N))) ∧
    Differentiable ℂ (fun s => ∫ z in gammaFundamentalSet (CongruenceSubgroup.Gamma0 N),
      rankinEpsteinIntegrand N k f g d s z) ∧
    ∀ σ₀ σ₁ : ℝ, ∃ C : ℝ, ∀ s : ℂ, σ₀ ≤ s.re → s.re ≤ σ₁ →
      ‖∫ z in gammaFundamentalSet (CongruenceSubgroup.Gamma0 N),
        rankinEpsteinIntegrand N k f g d s z‖
        ≤ C := by
  have : NeZero N := ⟨hN.ne'⟩
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd hN
  have hfc := f.holo'.continuous
  have hgc := g.holo'.continuous
  set D := gammaFundamentalSet (CongruenceSubgroup.Gamma0 N) with hD
  have hDfin : volume D < ⊤ :=
    lt_top_iff_ne_top.2 (CuspForm.volume_gammaFundamentalSet_ne_top (N := N))
  have hint : ∀ s : ℂ, IntegrableOn (rankinEpsteinIntegrand N k f g d s) D := fun s => by
    obtain ⟨K, hK⟩ := exists_norm_rankinEpsteinIntegrand_le hN f g hinv hd s.re s.re
    exact Measure.integrableOn_of_bounded hDfin.ne
      (continuous_rankinEpsteinIntegrand hN hfc hgc hd0 s).aestronglyMeasurable
      (Filter.Eventually.of_forall (hK s le_rfl le_rfl))
  refine ⟨hint, fun s₀ => ?_, fun σ₀ σ₁ => ?_⟩
  · -- dominated differentiation, with Cauchy's estimate for the derivative
    obtain ⟨K, hK⟩ := exists_norm_rankinEpsteinIntegrand_le hN f g hinv hd (s₀.re - 2) (s₀.re + 2)
    set F' : ℂ → ℍ → ℂ := fun s z => deriv (fun t => rankinEpsteinIntegrand N k f g d t z) s
    have hderiv : ∀ z s, HasDerivAt (fun t => rankinEpsteinIntegrand N k f g d t z) (F' s z) s :=
      fun z s => ((differentiable_rankinEpsteinIntegrand (k := k) hN f g hd0 z) s).hasDerivAt
    have hball : Metric.ball s₀ 1 ∈ 𝓝 s₀ := Metric.ball_mem_nhds _ one_pos
    have hbound : ∀ z, ∀ s ∈ Metric.ball s₀ 1, ‖F' s z‖ ≤ K := by
      intro z s hs
      have h := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := s) (R := 1) (C := K)
        one_pos (differentiable_rankinEpsteinIntegrand (k := k) hN f g hd0 z).diffContOnCl ?_
      · simpa using h
      intro t ht
      have hts : ‖t - s‖ = 1 := by simpa [dist_eq_norm] using ht
      have hss : ‖s - s₀‖ < 1 := by simpa [dist_eq_norm] using hs
      have h1 : |(t - s₀).re| ≤ 2 := by
        refine (Complex.abs_re_le_norm _).trans ?_
        calc ‖t - s₀‖ = ‖(t - s) + (s - s₀)‖ := by ring_nf
          _ ≤ ‖t - s‖ + ‖s - s₀‖ := norm_add_le _ _
          _ ≤ 2 := by linarith
      rw [Complex.sub_re, abs_le] at h1
      exact hK t (by linarith) (by linarith) z
    have hmeas' : AEStronglyMeasurable (F' s₀) (volume.restrict D) := by
      have hlim : ∀ z, Tendsto (fun n : ℕ => ((n : ℂ) + 1) •
          (rankinEpsteinIntegrand N k f g d (s₀ + 1 / ((n : ℂ) + 1)) z -
            rankinEpsteinIntegrand N k f g d s₀ z)) atTop (𝓝 (F' s₀ z)) := by
        intro z
        have h := (hderiv z s₀).tendsto_slope_zero
        have hseq : Tendsto (fun n : ℕ => 1 / ((n : ℂ) + 1)) atTop (𝓝[≠] 0) := by
          refine tendsto_nhdsWithin_iff.2 ⟨?_, Filter.Eventually.of_forall fun n => ?_⟩
          · have h0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
              tendsto_one_div_add_atTop_nhds_zero_nat
            have h' := (Complex.continuous_ofReal.tendsto 0).comp h0
            simpa [Function.comp_def] using h'
          · simp only [Set.mem_compl_iff, Set.mem_singleton_iff, one_div, inv_eq_zero]
            exact_mod_cast Nat.succ_ne_zero n
        have := h.comp hseq
        refine this.congr fun n => ?_
        simp
      refine aestronglyMeasurable_of_tendsto_ae atTop (fun n => ?_)
        (Filter.Eventually.of_forall hlim)
      refine Continuous.aestronglyMeasurable ?_
      exact (continuous_const (y := ((n : ℂ) + 1))).smul
        ((continuous_rankinEpsteinIntegrand hN hfc hgc hd0 _).sub
        (continuous_rankinEpsteinIntegrand hN hfc hgc hd0 _))
    have : IsFiniteMeasure (volume.restrict D) := ⟨by rwa [Measure.restrict_apply_univ]⟩
    have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict D)
      (bound := fun _ => K) hball
      (Filter.Eventually.of_forall fun s =>
        (continuous_rankinEpsteinIntegrand hN hfc hgc hd0 s).aestronglyMeasurable) (hint s₀) hmeas'
      (Filter.Eventually.of_forall fun z s hs => hbound z s hs)
      (integrable_const K) (Filter.Eventually.of_forall fun z s _ => hderiv z s)
    exact h.2.differentiableAt
  · obtain ⟨K, hK⟩ := exists_norm_rankinEpsteinIntegrand_le hN f g hinv hd σ₀ σ₁
    refine ⟨K * volume.real D, fun s hs₀ hs₁ => ?_⟩
    exact norm_setIntegral_le_of_norm_le_const hDfin fun z _ => hK s hs₀ hs₁ z

-- The Rankin–Epstein integrals for cusp forms on `Γ₀(N)`, through `CuspForm.restrict`.
theorem rankinEpsteinIntegral_properties {N : ℕ} (hN : 0 < N) {k : ℤ}
    (f g : CuspForm (CongruenceSubgroup.Gamma0 N) k) {d : ℕ} (hd : d ∣ N) :
    (∀ s : ℂ, IntegrableOn (rankinEpsteinIntegrand N k f g d s)
      (gammaFundamentalSet (CongruenceSubgroup.Gamma0 N))) ∧
    Differentiable ℂ (fun s => ∫ z in gammaFundamentalSet (CongruenceSubgroup.Gamma0 N),
      rankinEpsteinIntegrand N k f g d s z) ∧
    ∀ σ₀ σ₁ : ℝ, ∃ C : ℝ, ∀ s : ℂ, σ₀ ≤ s.re → s.re ≤ σ₁ →
      ‖∫ z in gammaFundamentalSet (CongruenceSubgroup.Gamma0 N),
        rankinEpsteinIntegrand N k f g d s z‖ ≤ C := by
  have hle := Subgroup.map_mono (f := Matrix.SpecialLinearGroup.mapGL ℝ)
    (CongruenceSubgroup.Gamma1_in_Gamma0 N)
  have h := rankinEpsteinIntegral_properties_of_gamma1 hN (CuspForm.restrict hle f)
    (CuspForm.restrict hle g) (fun γ hγ z => by
      simp only [CuspForm.coe_restrict]
      exact SlashInvariantFormClass.norm_petersson_smul (Subgroup.mem_map_of_mem _ hγ)) hd
  simpa only [CuspForm.coe_restrict] using h

end MetaMathlibExt
