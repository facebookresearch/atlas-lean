/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.HyperbolicStripIntegral
public import MathlibExt.NumberTheory.ModularForms.EisensteinSeriesGamma0Unfolding

/-!
# Rankin's unfolding identity on `Γ₀(N)`

For cusp forms `f = ∑ a_n qⁿ` and `g = ∑ b_n qⁿ` of weight `k` on `Γ₀(N)` and `Re s > 1`,
`∫_D f ḡ y^k E_N(z, s) dμ = (4π)^{-(s+k-1)} Γ(s+k-1) ∑ a_n b̄_n n^{-(s+k-1)}`
(`MetaMathlibExt.rankin_unfolding_identity`).
-/

@[expose] public section

open MeasureTheory Set Complex UpperHalfPlane CongruenceSubgroup
open scoped ENNReal MatrixGroups

namespace MetaMathlibExt

-- The strip integral of a continuous function on the upper half-plane as an iterated integral.
lemma lintegral_strip_eq_iterated_of_continuous {G : ℍ → ℝ≥0∞} (hG : Continuous G) :
    ∫⁻ z in ModularGroup.strip, G z =
      ∫⁻ y in Ioi (0 : ℝ), ∫⁻ x in Ioc (0 : ℝ) 1,
        ENNReal.ofReal (y ^ (-2 : ℝ)) * G (ofComplex (x + y * Complex.I)) := by
  classical
  set U : Set ℂ := {w | 0 < w.im} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  set H : ℂ → ℝ≥0∞ := U.piecewise (G ∘ ofComplex) 0 with hH
  have hHm : Measurable H := by
    refine ContinuousOn.measurable_piecewise ?_ continuousOn_const hUo.measurableSet
    rw [continuousOn_iff_continuous_domRestrict]
    have he : U.domRestrict (G ∘ ofComplex) = G ∘ (fun w : U => (⟨w.1, w.2⟩ : ℍ)) := by
      funext w
      change G (ofComplex w.1) = G ⟨w.1, w.2⟩
      rw [ofComplex_apply_of_im_pos w.2]
    rw [he]
    exact hG.comp (UpperHalfPlane.isEmbedding_coe.continuous_iff.2 continuous_subtype_val)
  have hl := lintegral_strip_eq_iterated H hHm
  have hz : ∀ z : ℍ, H z = G z := fun z => by
    rw [hH, Set.piecewise_eq_of_mem _ _ _ (show (z : ℂ) ∈ U from z.im_pos)]
    simp [ofComplex_apply]
  simp_rw [hz] at hl
  rw [hl]
  refine setLIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
  refine setLIntegral_congr_fun measurableSet_Ioc fun x _ => ?_
  have hpos : (x + y * Complex.I : ℂ) ∈ U := by simpa [hU] using hy
  rw [hH, Set.piecewise_eq_of_mem _ _ _ hpos]
  rfl

-- The same for the Bochner integral of a continuous function whose norm has a finite integral.
lemma integral_strip_eq_iterated_of_continuous {Φ : ℍ → ℂ} (hΦ : Continuous Φ)
    (hfin : ∫⁻ z in ModularGroup.strip, ‖Φ z‖ₑ ≠ ⊤) :
    ∫ z in ModularGroup.strip, Φ z =
      ∫ y in Ioi (0 : ℝ), ∫ x in Ioc (0 : ℝ) 1,
        (y ^ (-2 : ℝ) : ℝ) • Φ (ofComplex (x + y * Complex.I)) := by
  classical
  set U : Set ℂ := {w | 0 < w.im} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  set H : ℂ → ℂ := U.piecewise (Φ ∘ ofComplex) 0 with hH
  have hHm : Measurable H := by
    refine ContinuousOn.measurable_piecewise ?_ continuousOn_const hUo.measurableSet
    rw [continuousOn_iff_continuous_domRestrict]
    have he : U.domRestrict (Φ ∘ ofComplex) = Φ ∘ (fun w : U => (⟨w.1, w.2⟩ : ℍ)) := by
      funext w
      change Φ (ofComplex w.1) = Φ ⟨w.1, w.2⟩
      rw [ofComplex_apply_of_im_pos w.2]
    rw [he]
    exact hΦ.comp (UpperHalfPlane.isEmbedding_coe.continuous_iff.2 continuous_subtype_val)
  have hz : ∀ z : ℍ, H z = Φ z := fun z => by
    rw [hH, Set.piecewise_eq_of_mem _ _ _ (show (z : ℂ) ∈ U from z.im_pos)]
    simp [ofComplex_apply]
  have hfin' : ∫⁻ z in ModularGroup.strip, ‖H z‖ₑ ≠ ⊤ := by simpa [hz] using hfin
  have hl := integral_strip_eq_iterated H hHm hfin'
  simp_rw [hz] at hl
  rw [hl]
  refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
  refine setIntegral_congr_fun measurableSet_Ioc fun x _ => ?_
  have hpos : (x + y * Complex.I : ℂ) ∈ U := by simpa [hU] using hy
  simp only [hH, Set.piecewise_eq_of_mem _ _ _ hpos]
  rfl

-- `f(z) conj(g(z)) y^k` is invariant under `Γ₀(N)` for `f, g` of weight `k` on `Γ₀(N)`.
lemma rankinProduct_smul {N : ℕ} {k : ℤ} (f g : CuspForm (Gamma0 N) k) {γ : SL(2, ℤ)}
    (hγ : γ ∈ Gamma0 N) (z : ℍ) :
    f (γ • z) * (starRingEnd ℂ) (g (γ • z)) * (((γ • z).im : ℝ) : ℂ) ^ k =
      f z * (starRingEnd ℂ) (g z) * ((z.im : ℝ) : ℂ) ^ k := by
  set d := denom (Matrix.SpecialLinearGroup.toGL
    ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)) γ)) (z : ℂ) with hd
  have hd0 : d ≠ 0 := denom_ne_zero _ z
  have hn0 : (Complex.normSq d : ℂ) ≠ 0 := by
    exact_mod_cast (Complex.normSq_pos.2 hd0).ne'
  rw [SlashInvariantForm.slash_action_eqn_SL'' f hγ z,
    SlashInvariantForm.slash_action_eqn_SL'' g hγ z, ModularGroup.im_smul_eq_div_normSq, ← hd,
    map_mul, map_zpow₀, Complex.ofReal_div, div_zpow]
  have hmul : d ^ k * (starRingEnd ℂ) d ^ k = (Complex.normSq d : ℂ) ^ k := by
    rw [← mul_zpow, Complex.mul_conj]
  have hz0 : ((z.im : ℝ) : ℂ) ^ k ≠ 0 := zpow_ne_zero _ (by exact_mod_cast z.im_pos.ne')
  field_simp
  linear_combination (f z * (starRingEnd ℂ) (g z)) * hmul

-- On the line `Im w = y > 0`, a cusp form is its `q`-series.
lemma cuspForm_ofComplex_eq_qSeries {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic] {k : ℤ}
    {F : Type*} [FunLike F ℍ ℂ] [CuspFormClass F Γ k] (f : F) (hΓ : (1 : ℝ) ∈ Γ.strictPeriods)
    (x : ℝ) {y : ℝ} (hy : 0 < y) :
    f (ofComplex (x + y * Complex.I)) =
      qSeries (fun n => (qExpansion 1 f).coeff n) (x + y * Complex.I) := by
  have hpos : 0 < (x + y * Complex.I : ℂ).im := by simpa using hy
  rw [ofComplex_apply_of_im_pos hpos, eq_qSeries_qExpansion f hΓ]

-- The strip integral of `|f|² y^{σ + k}` (hyperbolic measure) is finite for `σ > 1`.
lemma lintegral_strip_norm_sq_im_ne_top {N : ℕ} [NeZero N] {k : ℤ} (hk : 0 ≤ k)
    (f : CuspForm (Gamma1 N) k) {σ : ℝ} (hσ : 1 < σ) :
    ∫⁻ z in ModularGroup.strip, ENNReal.ofReal (‖f z‖ ^ 2 * z.im ^ (σ + k)) ≠ ⊤ := by
  have h1 : (1 : ℝ) ∈ ((Gamma1 N : Subgroup SL(2, ℤ)) :
      Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
    rw [strictPeriods_Gamma1]; exact AddSubgroup.mem_zmultiples 1
  have hc : Continuous fun z : ℍ => ENNReal.ofReal (‖f z‖ ^ 2 * z.im ^ (σ + k)) := by
    refine ENNReal.continuous_ofReal.comp ?_
    exact ((ModularFormClass.continuous f).norm.pow 2).mul
      (UpperHalfPlane.continuous_im.rpow_const fun z => Or.inl z.im_pos.ne')
  rw [lintegral_strip_eq_iterated_of_continuous hc]
  convert lintegral_strip_norm_sq_ne_top f h1 hk hσ using 1
  refine setLIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
  refine setLIntegral_congr_fun measurableSet_Ioc fun x _ => ?_
  have hy0 : 0 < y := hy
  have him : (ofComplex (x + y * Complex.I)).im = y := by
    rw [ofComplex_apply_of_im_pos (by simpa using hy0)]; simp [UpperHalfPlane.im]
  rw [him, cuspForm_ofComplex_eq_qSeries f h1 x hy0, ← ENNReal.ofReal_mul
    (Real.rpow_nonneg hy0.le _)]
  congr 1
  have : y ^ (-2 : ℝ) * y ^ (σ + k) = y ^ (σ + k - 2) := by
    rw [← Real.rpow_add hy0]; ring_nf
  rw [← this]; ring

/-- **Rankin's unfolding identity on `Γ₀(N)`.** Let `N ≥ 1`, let `k ≥ 0` be an integer, and let `f =
∑ a_n qⁿ` and `g = ∑ b_n qⁿ` (`a_n = (qExpansion 1 f).coeff n`) be cusp forms of weight `k` on
`Γ₁(N)` such that `f(z) conj(g(z)) y^k` is invariant under `Γ₀(N)`: for example cusp forms on
`Γ₀(N)` (`rankinProduct_smul`), or cusp forms of type `(k, ε)` for one Dirichlet character `ε`. For
`z = x + iy` in the upper half-plane and `Re s > 1` let $$E_N(z, s) = y^s + \sum_{c > 0,\ N \mid c}
\ \sum_{(c, d) = 1} \frac{y^s}{|cz + d|^{2s}}$$ be the Eisenstein series of `Γ₀(N)` at `∞`
(`eisensteinSeriesGamma0 N z s`), let `D = gammaFundamentalSet Γ₀(N)`, a fundamental set for
`Γ₀(N)`, and let `dμ = dx dy / y²` be the
hyperbolic measure. Then for `Re s > 1`:
1. the series of `E_N(z, s)` converges absolutely;
2. `f(z) conj(g(z)) y^k E_N(z, s)` is integrable on `D`;
3. `∑ a_n conj(b_n) n^{-(s+k-1)}` converges absolutely, and
$$\int_D f(z)\, \overline{g(z)}\, y^k E_N(z, s)\, d\mu(z) = (4\pi)^{-(s+k-1)}\, \Gamma(s + k - 1)
  \sum_{n \ge 1} a_n \overline{b_n}\, n^{-(s+k-1)};$$
4. in particular `∑ |a_n|² n^{-w}` converges absolutely for `Re w > k`.

Since `f(z) conj(g(z)) y^k` is invariant under `Γ₀(N)`, the integral over `D` unfolds into one over
the strip `0 ≤ x < 1`, `y > 0` (`integral_gammaFundamentalSet_mul_eisensteinSeriesGamma0`). There
the hyperbolic measure is `dx dy / y²`, and the product of the `q`-expansions integrates to the
right side (`rankin_integral_strip`); the strip integrals of `|f|² y^{σ + k - 2}` are finite for `σ
> 1` (`lintegral_strip_norm_sq_ne_top`).

Source: A. P. Ogg, *On a convolution of L-series*, Invent. Math. 7 (1969), 297–312, §2, p. 302,
and W.-C. W. Li, *Newforms and functional equations*, Math. Ann. 212 (1975), 285–315, §4,
p. 312, for the identity (cited, not read); the proof here composes the unfolding and the strip
integral and is worked out here. -/
theorem rankin_unfolding_identity {N : ℕ} [NeZero N] {k : ℤ} (hk : 0 ≤ k)
    (f g : CuspForm (Gamma1 N) k)
    (hinv : ∀ γ ∈ Gamma0 N, ∀ z : ℍ, f (γ • z) * (starRingEnd ℂ) (g (γ • z)) *
      (((γ • z).im : ℝ) : ℂ) ^ k = f z * (starRingEnd ℂ) (g z) * ((z.im : ℝ) : ℂ) ^ k)
    {s : ℂ} (hs : 1 < s.re) :
    (∀ z : ℂ, 0 < z.im →
      Summable (fun p : {p : ℤ × ℤ // 0 < p.1 ∧ (N : ℤ) ∣ p.1 ∧ IsCoprime p.1 p.2} =>
        ‖(z.im : ℂ) ^ s / ((Complex.normSq ((p.1.1 : ℂ) * z + p.1.2) : ℝ) : ℂ) ^ s‖)) ∧
    IntegrableOn (fun z : ℍ => f z * (starRingEnd ℂ) (g z) * ((z.im : ℝ) : ℂ) ^ k *
      eisensteinSeriesGamma0 N z s) (gammaFundamentalSet (Gamma0 N)) ∧
    Summable (fun n : ℕ => ‖(qExpansion 1 f).coeff n * (starRingEnd ℂ) ((qExpansion 1 g).coeff n) *
      (n : ℂ) ^ (-(s + k - 1))‖) ∧
    ∫ z in gammaFundamentalSet (Gamma0 N),
        f z * (starRingEnd ℂ) (g z) * ((z.im : ℝ) : ℂ) ^ k * eisensteinSeriesGamma0 N z s =
      (4 * Real.pi : ℂ) ^ (-(s + k - 1)) * Complex.Gamma (s + k - 1) *
        ∑' n : ℕ, (qExpansion 1 f).coeff n * (starRingEnd ℂ) ((qExpansion 1 g).coeff n) *
          (n : ℂ) ^ (-(s + k - 1)) ∧
    ∀ w : ℂ, (k : ℝ) < w.re →
      Summable (fun n : ℕ => ‖(qExpansion 1 f).coeff n *
        (starRingEnd ℂ) ((qExpansion 1 f).coeff n) * (n : ℂ) ^ (-w)‖) := by
  set a := fun n => (qExpansion 1 f).coeff n with ha
  set b := fun n => (qExpansion 1 g).coeff n with hb
  have h1 : (1 : ℝ) ∈ ((Gamma1 N : Subgroup SL(2, ℤ)) :
      Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
    rw [strictPeriods_Gamma1]; exact AddSubgroup.mem_zmultiples 1
  have ha0 : a 0 = 0 := CuspFormClass.qExpansion_coeff_zero f one_pos h1
  have hb0 : b 0 = 0 := CuspFormClass.qExpansion_coeff_zero g one_pos h1
  have has : ∀ y : ℝ, 0 < y → Summable fun n : ℕ => ‖a n‖ * Real.exp (-(2 * Real.pi * n * y)) :=
    fun y hy => summable_norm_qExpansion_coeff_mul_exp f h1 hy
  have hbs : ∀ y : ℝ, 0 < y → Summable fun n : ℕ => ‖b n‖ * Real.exp (-(2 * Real.pi * n * y)) :=
    fun y hy => summable_norm_qExpansion_coeff_mul_exp g h1 hy
  have hkR : (0 : ℝ) ≤ k := by exact_mod_cast hk
  have hR := rankin_integral_strip k a b ha0 hb0 has hbs
  -- the `in particular`
  have hpart : ∀ w : ℂ, (k : ℝ) < w.re → Summable (fun n : ℕ => ‖a n *
      (starRingEnd ℂ) (a n) * (n : ℂ) ^ (-w)‖) := by
    intro w hw
    have hRa := rankin_integral_strip k a a ha0 ha0 has has
    have hσ : 1 < (w - k + 1).re := by simp; linarith
    have hfin := lintegral_strip_norm_sq_ne_top f h1 hk hσ
    have h := (hRa.2 (w - k + 1) (by simp; linarith) hfin hfin).1
    simpa [show w - k + 1 + k - 1 = w by ring] using h
  -- the integrand and its invariance
  set F : ℍ → ℂ := fun z => f z * (starRingEnd ℂ) (g z) * ((z.im : ℝ) : ℂ) ^ k with hF
  have hFc : Continuous F := by
    refine ((ModularFormClass.continuous f).mul
      (Complex.continuous_conj.comp (ModularFormClass.continuous g))).mul ?_
    exact (Complex.continuous_ofReal.comp UpperHalfPlane.continuous_im).zpow₀ k
      fun z => Or.inl (by simpa using z.im_pos.ne')
  have hinv : ∀ γ ∈ Gamma0 N, ∀ z, F (γ • z) = F z := hinv
  -- finiteness for the unfolding
  set σ := s.re with hσdef
  have hnormF : ∀ z : ℍ, ‖F z‖ₑ * ENNReal.ofReal (z.im ^ σ) ≤
      ENNReal.ofReal (‖f z‖ ^ 2 * z.im ^ (σ + k)) +
        ENNReal.ofReal (‖g z‖ ^ 2 * z.im ^ (σ + k)) := by
    intro z
    have hy := z.im_pos
    have hn : ‖F z‖ = ‖f z‖ * ‖g z‖ * z.im ^ k := by
      simp only [hF, norm_mul, Complex.norm_conj, norm_zpow, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hy]
    have hpow : z.im ^ k * z.im ^ σ = z.im ^ (σ + k) := by
      rw [← Real.rpow_intCast, ← Real.rpow_add hy]; ring_nf
    rw [← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _), ← ENNReal.ofReal_add
      (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hn, mul_assoc, hpow]
    have h0 : 0 ≤ z.im ^ (σ + k) := Real.rpow_nonneg hy.le _
    nlinarith [sq_nonneg (‖f z‖ - ‖g z‖), norm_nonneg (f z), norm_nonneg (g z)]
  have hcf : ∀ h : CuspForm (Gamma1 N) k, Measurable fun z : ℍ =>
      ENNReal.ofReal (‖h z‖ ^ 2 * z.im ^ (σ + k)) := fun h =>
    (((ModularFormClass.continuous h).norm.pow 2).mul
      (UpperHalfPlane.continuous_im.rpow_const fun z => Or.inl z.im_pos.ne')
      ).measurable.ennreal_ofReal
  have hint : ∫⁻ z in ModularGroup.strip, ‖F z‖ₑ * ENNReal.ofReal (z.im ^ σ) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (lintegral_mono hnormF)
    rw [lintegral_add_left (hcf f)]
    exact ENNReal.add_ne_top.2 ⟨lintegral_strip_norm_sq_im_ne_top hk f hs,
      lintegral_strip_norm_sq_im_ne_top hk g hs⟩
  obtain ⟨hI, hE⟩ := integral_gammaFundamentalSet_mul_eisensteinSeriesGamma0 N hFc.measurable
    hinv hs hint
  -- the strip integral as an iterated integral
  set Φ : ℍ → ℂ := fun z => F z * ((z.im : ℝ) : ℂ) ^ s with hΦ
  have hΦc : Continuous Φ := hFc.mul ((Complex.continuous_ofReal.comp
    UpperHalfPlane.continuous_im).cpow continuous_const
      fun z => Or.inl (by simpa using z.im_pos))
  have hΦfin : ∫⁻ z in ModularGroup.strip, ‖Φ z‖ₑ ≠ ⊤ := by
    simpa only [hΦ, eNorm_mul, enorm_im_cpow] using hint
  have hfa := lintegral_strip_norm_sq_ne_top f h1 hk hs
  have hfb := lintegral_strip_norm_sq_ne_top g h1 hk hs
  obtain ⟨hsum, hid⟩ := hR.2 s (by linarith) hfa hfb
  have hiter : ∫ z in ModularGroup.strip, Φ z =
      ∫ y in Ioi (0 : ℝ), (∫ x in (0 : ℝ)..1,
        qSeries a (x + y * Complex.I) * (starRingEnd ℂ) (qSeries b (x + y * Complex.I))) *
          (y : ℂ) ^ (s + k - 2) := by
    rw [integral_strip_eq_iterated_of_continuous hΦc hΦfin]
    refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
    have hy0 : 0 < y := hy
    have him : ∀ x : ℝ, (ofComplex (x + y * Complex.I)).im = y := fun x => by
      rw [ofComplex_apply_of_im_pos (by simpa using hy0)]; simp [UpperHalfPlane.im]
    have hc : ((y ^ (-2 : ℝ) : ℝ) : ℂ) * ((y : ℝ) : ℂ) ^ k * ((y : ℝ) : ℂ) ^ s =
        (y : ℂ) ^ (s + k - 2) := by
      have hy' : (y : ℂ) ≠ 0 := by exact_mod_cast hy0.ne'
      rw [Complex.ofReal_cpow hy0.le, ← Complex.cpow_intCast, ← Complex.cpow_add _ _ hy',
        ← Complex.cpow_add _ _ hy']
      congr 1
      push_cast
      ring
    rw [intervalIntegral.integral_of_le zero_le_one, ← integral_mul_const]
    refine setIntegral_congr_fun measurableSet_Ioc fun x _ => ?_
    simp only [hΦ, hF, him x, cuspForm_ofComplex_eq_qSeries f h1 x hy0,
      cuspForm_ofComplex_eq_qSeries g h1 x hy0, Complex.real_smul]
    rw [← hc]
    ring
  refine ⟨fun z hz => ((eisensteinSeriesGamma0_convergence N).1 z hz s hs).1, hI, hsum, ?_, hpart⟩
  rw [hE]
  change ∫ z in ModularGroup.strip, Φ z = _
  rw [hiter, hid]

end MetaMathlibExt
