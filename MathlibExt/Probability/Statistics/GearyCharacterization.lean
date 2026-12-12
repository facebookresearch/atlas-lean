/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.CochranIndependence
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import MathlibExt.Probability.FiniteProbability
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic

/-!
# Normal characterization by the sample mean and sample variance

Testing the squared deviations against characters of the sum determines a differential
equation for the parent characteristic function. On each interval where the function does
not vanish its logarithmic derivative is affine. An open-and-closed argument extends the
Gaussian formula globally without assuming the characteristic function has no zeros.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Finset Complex
open scoped Topology NNReal
namespace ProbabilityTheory.Geary

private lemma gaussian_ode {F : ℝ → ℂ} (hF : ContDiff ℝ 2 F) (h0 : F 0 = 1) (b v : ℂ)
    (hb : deriv F 0 = b)
    (he : ∀ t, F t ≠ 0 → deriv (deriv F) t * F t - (deriv F t) ^ 2 = -v * (F t) ^ 2) :
    ∀ t : ℝ, F t = cexp (b * t - v * t ^ 2 / 2) := by
  let A (t : ℝ) : ℂ := b - v * t
  let G (t : ℝ) := cexp (b * t - v * t ^ 2 / 2)
  have lin (t : ℝ) : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) 1 t := by
    exact Complex.ofRealCLM.hasDerivAt
  have dA (t) : HasDerivAt A (-v) t := by
    convert (hasDerivAt_const t b).sub ((lin t).const_mul v) using 1; simp
  have dG (t) : HasDerivAt G (G t * A t) t := by
    have h := ((lin t).const_mul b).sub ((((lin t).pow 2).const_mul v).div_const 2)
    convert h.cexp using 1; dsimp [A, G]; ring
  have dF (t) := (hF.differentiable (by norm_num) t).hasDerivAt
  have df : Differentiable ℝ (deriv F) := by
    simpa only [iteratedDeriv_one] using hF.differentiable_iteratedDeriv 1 (by norm_num)
  let S := {t : ℝ | F t = G t ∧ deriv F t = A t * F t}
  have cG : Continuous G := continuous_iff_continuousAt.2 fun t ↦ (dG t).continuousAt
  have cA : Continuous A := continuous_iff_continuousAt.2 fun t ↦ (dA t).continuousAt
  have sc : IsClosed S := (isClosed_eq hF.continuous cG).inter
    (isClosed_eq df.continuous (cA.mul hF.continuous))
  have so : IsOpen S := by
    rw [Metric.isOpen_iff]; intro x hx
    obtain ⟨hxg, hxa⟩ := hx
    have nz : F x ≠ 0 := hxg ▸ Complex.exp_ne_zero _
    obtain ⟨r, hr, hB⟩ := Metric.eventually_nhds_iff.1 (hF.continuous.continuousAt.eventually_ne nz)
    let B := Metric.ball x r
    have hnx (y) (hy : y ∈ B) := hB hy
    have hxB : x ∈ B := Metric.mem_ball_self hr
    have const {H : ℝ → ℂ} (hH : ∀ y ∈ B, HasDerivAt H 0 y) {y} (hy : y ∈ B) : H y = H x :=
      Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball x r).isPreconnected
        (fun z hz ↦ (hH z hz).differentiableAt.differentiableWithinAt)
        (fun z hz ↦ (hH z hz).deriv) hy hxB
    have hratio (y) (hy : y ∈ B) : deriv F y = A y * F y := by
      have dh (z) (hz : z ∈ B) : HasDerivAt (fun t ↦ deriv F t / F t - A t) 0 z := by
        convert (((df z).hasDerivAt.div (dF z) (hnx z hz)).sub (dA z)) using 1
        rw [← sq, he z (hnx z hz)]; field_simp [hnx z hz]; ring
      have e := const dh hy
      change deriv F y / F y - A y = deriv F x / F x - A x at e
      rw [hxa, mul_div_cancel_right₀ _ nz, sub_self, sub_eq_zero, div_eq_iff (hnx y hy)] at e
      exact e
    refine ⟨r, hr, fun y hy ↦ ⟨?_, hratio y hy⟩⟩
    have dh (z) (hz : z ∈ B) : HasDerivAt (fun t ↦ F t / G t) 0 z := by
      convert (dF z).div (dG z) (Complex.exp_ne_zero _) using 1
      rw [hratio z hz]; ring
    have e := const dh hy
    change F y / G y = F x / G x at e
    rw [hxg, div_self (Complex.exp_ne_zero _), div_eq_one_iff_eq (Complex.exp_ne_zero _)] at e
    exact e
  have hS := (show IsClopen S from ⟨sc, so⟩).eq_univ ⟨0, by simp [S, G, A, h0, hb]⟩
  intro t; exact (show t ∈ S from hS ▸ mem_univ t).1

private abbrev law (n : ℕ) (μ : Measure ℝ) := Measure.pi (fun _ : Fin n ↦ μ)
private abbrev total {n : ℕ} (x : Fin n → ℝ) := ∑ i, x i
private abbrev dev {n : ℕ} (x : Fin n → ℝ) := ∑ i, (x i - total x / n) ^ 2
private abbrev phase (t x : ℝ) := cexp ((t : ℂ) * x * I)

private lemma phase_total {n : ℕ} (t : ℝ) (x : Fin n → ℝ) :
    phase t (total x) = ∏ i, phase t (x i) := by
  unfold phase total; rw [← Complex.exp_sum, Complex.ofReal_sum, Finset.mul_sum, Finset.sum_mul]

private lemma int_phase_total (n : ℕ) (μ : Measure ℝ) [IsProbabilityMeasure μ] (t : ℝ) :
    (∫ x, phase t (total x) ∂law n μ) = charFun μ t ^ n := by
  simp_rw [phase_total]; simpa only [charFun_apply_real, Fintype.card_fin, phase] using
    (integral_fintype_prod_eq_pow (ι := Fin n) (μ := μ) (phase t))

private lemma twisted {n : ℕ} {μ : Measure ℝ} [IsProbabilityMeasure μ] (i : Fin n) (t : ℝ) :
    ∫ x, ((x i : ℝ) : ℂ) ^ 2 * phase t (total x) ∂law n μ =
      (∫ y, (y : ℂ) ^ 2 * phase t y ∂μ) * charFun μ t ^ (n - 1) := by
  let g (j : Fin n) (y : ℝ) := (if j = i then (y : ℂ) ^ 2 else 1) * phase t y
  have eq (x : Fin n → ℝ) : ∏ j, g j (x j) = (x i : ℂ) ^ 2 * phase t (total x) := by
    simp only [g, Finset.prod_mul_distrib, phase_total, Finset.prod_ite_eq',
      Finset.mem_univ, ite_true]
  rw [← funext eq, integral_fintype_prod_eq_prod, ← prod_erase_mul univ _ (mem_univ i), mul_comm]
  congr 1
  · simp [g]
  · calc
      _ = ∏ _j ∈ (univ : Finset (Fin n)).erase i, charFun μ t := by
        apply prod_congr rfl; intro j hj; simp [g,(mem_erase.1 hj).1, charFun_apply_real, phase]
      _ = _ := by simp

private lemma second (μ : Measure ℝ) [IsProbabilityMeasure μ] (h : MemLp id 2 μ) (t : ℝ) :
    ∫ x, (x : ℂ) ^ 2 * phase t x ∂μ = -deriv (deriv (charFun μ)) t := by
  have H := iteratedDeriv_charFun (n := 2) (t := t) (μ := μ) (by simpa using h)
  simpa only [iteratedDeriv_succ, iteratedDeriv_zero, Complex.I_sq, neg_one_mul, neg_neg, phase]
    using congrArg Neg.neg H.symm

private lemma sum_sq_dev {n : ℕ} (hn : n ≠ 0) (x : Fin n → ℝ) :
    dev x = (∑ i, (x i) ^ 2) - (total x) ^ 2 / n := by
  have h := MathlibExt.Probability.FiniteProbability.sum_sq_sub_sampleMean x
  simp only [MathlibExt.Probability.FiniteProbability.sampleMean_eq_sum_div, Fintype.card_fin] at h
  dsimp only [dev, total]
  rw [h]; field_simp [Nat.cast_ne_zero.mpr hn]

private lemma power_second (F : ℝ → ℂ) (h : ContDiff ℝ 2 F) (m : ℕ) (t : ℝ) :
    deriv (deriv (fun u ↦ F u ^ (m + 2))) t =
      (m + 2 : ℕ) * (m + 1 : ℕ) * F t ^ m * deriv F t ^ 2
        + (m + 2 : ℕ) * F t ^ (m + 1) * deriv (deriv F) t := by
  have d (u) := (h.differentiable (by norm_num) u).hasDerivAt
  have d' : Differentiable ℝ (deriv F) := by
    simpa only [iteratedDeriv_one] using h.differentiable_iteratedDeriv 1 (by norm_num)
  have e : deriv (fun u ↦ F u ^ (m + 2)) =
      fun u ↦ ((m + 2 : ℕ) : ℂ) * F u ^ (m + 1) * deriv F u := by
    funext u; exact ((d u).fun_pow (m + 2)).deriv
  rw [e, (((((d t).fun_pow (m + 1)).const_mul ((m + 2 : ℕ) : ℂ)).fun_mul (d' t).hasDerivAt)).deriv]
  simp only [Nat.add_one_sub_one]; ring

private lemma dev_transform (m : ℕ) (μ : Measure ℝ) [IsProbabilityMeasure μ] (h : MemLp id 2 μ)
    (t : ℝ) :
    (∫ x : Fin (m + 2) → ℝ, (dev x : ℂ) * phase t (total x) ∂law (m + 2) μ) =
      (m + 1 : ℕ) * charFun μ t ^ m *
        ((deriv (charFun μ) t) ^ 2 - charFun μ t * deriv (deriv (charFun μ)) t) := by
  let n := m + 2
  let P := law n μ
  let S : (Fin n → ℝ) → ℝ := total
  have hi (i : Fin n) : MemLp (fun x : Fin n → ℝ ↦ x i) 2 P :=
    h.comp_measurePreserving (measurePreserving_eval (fun _ ↦ μ) i)
  have hs : MemLp S 2 P := memLp_finsetSum univ (fun i _ ↦ hi i)
  have hm : Measurable S := by dsimp [S, total]; fun_prop
  have hphase : AEStronglyMeasurable (fun x ↦ phase t (S x)) P := by dsimp [phase]; fun_prop
  have hb (x : Fin n → ℝ) : ‖phase t (S x)‖ ≤ 1 := by
    rw [phase, ← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
  have H {f : (Fin n → ℝ) → ℝ} (hf : MemLp f 2 P) :
      Integrable (fun x ↦ (f x : ℂ) ^ 2 * phase t (S x)) P := by
    rw [show (fun x ↦ (f x : ℂ) ^ 2 * phase t (S x)) =
      (fun x ↦ ((f x ^ 2 : ℝ) : ℂ) * phase t (S x)) by ext; push_cast; rfl]
    exact hf.integrable_sq.ofReal.mul_bdd hphase (ae_of_all _ hb)
  have hn : n ≠ 0 := by omega
  have e (x : Fin n → ℝ) : (dev x : ℂ) * phase t (S x) =
      (∑ i, (x i : ℂ) ^ 2 * phase t (S x)) - (n : ℂ)⁻¹ * ((S x : ℂ) ^ 2 * phase t (S x)) := by
    rw [sum_sq_dev hn]; dsimp only [S, total]; push_cast; rw [← sum_mul]; ring
  change (∫ x, (dev x : ℂ) * phase t (S x) ∂P) = _
  simp_rw [e]; rw [integral_sub (integrable_finsetSum _ fun i _ ↦ H (hi i)) ((H hs).const_mul _),
    integral_finsetSum _ (fun i _ ↦ H (hi i)), integral_const_mul]
  have hmap : MemLp id 2 (P.map S) := (memLp_map_measure_iff (by fun_prop) hm.aemeasurable).2 hs
  have ec : charFun (P.map S) = fun u ↦ charFun μ u ^ (m + 2) := by
    funext u; rw [charFun_apply_real, integral_map hm.aemeasurable (by fun_prop)]
    change (∫ x, phase u (total x) ∂P) = _
    exact int_phase_total n μ u
  have se := second (P.map S) hmap t
  rw [integral_map hm.aemeasurable (by unfold phase; fun_prop), ec,
    power_second _ (contDiff_charFun (n := 2) (by simpa using h))] at se
  have ti (i : Fin n) := twisted (μ := μ) i t
  change (∑ i : Fin n, ∫ x, (x i : ℂ) ^ 2 * phase t (total x) ∂law n μ) - _ = _
  simp_rw [ti]; rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, second μ h t, se]
  have Hn : ((m + 2 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : m + 2 ≠ 0)
  dsimp only [n]; simp only [Nat.add_succ_sub_one, pow_succ (charFun μ t) m]
  field_simp [Hn]; push_cast; ring

/-- **A Fourier regression criterion for Gaussian sampling.**
Take $n\ge2$ independent copies of a real law with finite second moment. Let $T$ be their
sum and let $Q=\sum_i(X_i-T/n)^2$. If $\mathbb E[Qe^{itT}]=(n-1)v\,\mathbb E[e^{itT}]$
for every real $t$, the parent law is Gaussian with its own mean and variance parameter $v$.
The criterion includes $v=0$ and does not require a density or a nonvanishing characteristic
function as a hypothesis.

Sources:
- E. Lukacs, *Characterization of Populations by Properties of Suitable Statistics* (1956),
  [§6, Lemma 6.1, p. 204](https://digitalassets.lib.berkeley.edu/math/ucb/text/math_s3_v2_article-12.pdf#page=10),
  gives the Fourier criterion for constant regression. [Theorem 6.1 and its proof, p. 205](https://digitalassets.lib.berkeley.edu/math/ucb/text/math_s3_v2_article-12.pdf#page=11),
  apply it to a quadratic form and the sample sum for a nondegenerate parent with finite second
  moment. Lukacs credits R. G. Laha (1953) for sufficiency.
- D. Aït Aoudia, É. Marchand and F. Perron, *Linear forms, quadratic forms and the normal
  distribution*, [§1, (1.1)–(1.2), p. 2, and Example 1, p. 4](https://www.usherbrooke.ca/mathematiques/fileadmin/sites/mathematiques/documents/Recherche/Publications/Rapports_de_recherche/rr103.pdf#page=2),
  give the Fourier characterization for the sample variance.
- E. Benhamou, B. Guez and N. Paris, *Three remarkable properties of the Normal distribution*,
  [§4, proof of Proposition 1, (4.5)–(4.18), pp. 10–11](https://arxiv.org/pdf/1810.01768v3#page=10),
  derive the log-characteristic-function equation from independence. Here the identity at
  zero fixes the variance parameter, including zero; the proof continues the solution on
  the real line by an open-and-closed argument without taking a global logarithm. -/
public theorem gaussianReal_of_sumSqDev_fourier {n : ℕ} (hn : 2 ≤ n) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (hμ : MemLp id 2 μ) (v : ℝ≥0)
    (h : ∀ t : ℝ,
      (∫ x : Fin n → ℝ, ((∑ i, (x i - (∑ j, x j) / n) ^ 2 : ℝ) : ℂ) *
        cexp ((t : ℂ) * (∑ i, (x i : ℂ)) * I) ∂Measure.pi (fun _ : Fin n ↦ μ)) =
        ((n - 1 : ℕ) : ℂ) * v * charFun μ t ^ n) :
    μ = gaussianReal (∫ x, x ∂μ) v := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  let F := charFun μ
  let b : ℂ := (∫ x, x ∂μ) * I
  have hb : deriv F 0 = b := by
    have hx : MemLp id (1 : ℕ) μ := hμ.mono_exponent (by norm_num)
    simpa [F, b, iteratedDeriv_one, integral_complex_ofReal, mul_comm] using
      iteratedDeriv_charFun_zero hx
  have he (t : ℝ) (ht : F t ≠ 0) : deriv (deriv F) t * F t - deriv F t ^ 2 =
      -(v : ℂ) * F t ^ 2 := by
    have ht' := h t
    simp_rw [← Complex.ofReal_sum] at ht'
    change (∫ x, (dev x : ℂ) * phase t (total x) ∂law (m + 2) μ) = _ at ht'
    rw [dev_transform m μ hμ] at ht'
    change ((m + 1 : ℕ) : ℂ) * F t ^ m * _ = ((m + 1 : ℕ) : ℂ) * v * F t ^ (m + 2) at ht'
    have ne : ((m + 1 : ℕ) : ℂ) * F t ^ m ≠ 0 :=
      mul_ne_zero (by exact_mod_cast Nat.succ_ne_zero m) (pow_ne_zero _ ht)
    apply mul_left_cancel₀ ne
    linear_combination - ht'
  have sol := gaussian_ode (F := F)
    (by simpa using contDiff_charFun (n := 2) (μ := μ) (by simpa using hμ))
    (by simp [F]) b v hb he
  apply Measure.ext_of_charFun; funext t; rw [charFun_gaussianReal]
  change F t = _; rw [sol]; dsimp [b]; ring_nf

/-- **Geary's characterization by independence of the sample mean and variance.**
For any one sample size $n\ge2$, take $n$ i.i.d. observations from a real distribution with
finite second moment. Their mean is independent of the sum of squared deviations from the
mean (equivalently, of the unbiased sample variance) if and only if the parent distribution
is Gaussian. A point mass is included as a Gaussian of variance zero.

Sources:
- E. Lukacs, *Characterization of Populations by Properties of Suitable Statistics* (1956),
  [§4, Theorem 4.1 and the following paragraph, p. 200](https://digitalassets.lib.berkeley.edu/math/ucb/text/math_s3_v2_article-12.pdf#page=6),
  states the independence characterization. Lukacs credits Fisher for Gaussian independence,
  Geary (1936) for the converse with moments of all orders, and Lukacs (1942) for the converse
  assuming only a second moment.
- E. Benhamou, B. Guez and N. Paris, *Three remarkable properties of the Normal distribution*,
  [§4, Proposition 1 and Remark 4.1, p. 9](https://arxiv.org/pdf/1810.01768v3#page=9), state the characterization;
  [(4.5)–(4.18), pp. 10–11](https://arxiv.org/pdf/1810.01768v3#page=10), give the log-characteristic-function calculation.
  Here the result is formulated for a product of real probability measures, including point
  masses, using the unnormalized sum of squared deviations. -/
public theorem indepFun_mean_sumSqDev_iff_gaussianReal {n : ℕ} (hn : 2 ≤ n) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (hμ : MemLp id 2 μ) :
    IndepFun (fun x : Fin n → ℝ ↦ (∑ i, x i) / n)
        (fun x ↦ ∑ i, (x i - (∑ j, x j) / n) ^ 2) (Measure.pi fun _ : Fin n ↦ μ) ↔
      μ = gaussianReal (∫ x, x ∂μ) (Var[id; μ]).toNNReal := by
  constructor
  · intro hi
    let P := law n μ
    let q : ℝ := ∫ x, dev x ∂P
    have hq : 0 ≤ q := integral_nonneg fun x ↦ Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    let v : ℝ≥0 := ⟨q / (n - 1 : ℕ), by positivity⟩
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have hn₁ : ((n - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : n - 1 ≠ 0)
    have hnq : ((n - 1 : ℕ) : ℂ) * v = (q : ℂ) := by
      change _ * ((q / (n - 1 : ℕ) : ℝ) : ℂ) = _; exact_mod_cast mul_div_cancel₀ q hn₁
    have normal := gaussianReal_of_sumSqDev_fourier hn μ hμ v (fun t ↦ ?_)
    · have : IsGaussian μ := normal ▸ inferInstanceAs (IsGaussian (gaussianReal _ _))
      exact IsGaussian.eq_gaussianReal μ this
    have H := hi.symm.integral_fun_comp_mul_comp (f := fun x : ℝ ↦ (x : ℂ))
      (g := fun x : ℝ ↦ phase t (x * n)) (by fun_prop) (by fun_prop) (by fun_prop)
      (by unfold phase; fun_prop)
    simp_rw [div_mul_cancel₀ _ hn'] at H
    simp_rw [← Complex.ofReal_sum]; rw [hnq]; change (∫ x, (dev x : ℂ) * phase t (total x) ∂P) = _
    change (∫ x, (dev x : ℂ) * phase t (total x) ∂P) = _ at H
    rw [H, integral_complex_ofReal]; congr 1
    exact int_phase_total n μ t
  · intro h; rw [h]
    exact indepFun_sampleMean_sumSqDev _ _

/-- **Constant conditional mean of the sample dispersion characterizes the parent law.**
For $n\ge2$ i.i.d. real observations of finite second moment, let $T$ be the sample sum and
$Q$ the sum of squared deviations from the sample mean. If $\mathbb E[Q\mid T]=(n-1)v$
almost surely, then the common law is Gaussian with its own mean and variance $v$.
Full independence of the sample mean and sample variance is not assumed.

Sources:
- E. Lukacs, *Characterization of Populations by Properties of Suitable Statistics* (1956),
  [§6, Lemma 6.1, p. 204](https://digitalassets.lib.berkeley.edu/math/ucb/text/math_s3_v2_article-12.pdf#page=10),
  relates constant regression to the Fourier identity. [Theorem 6.1 and its proof, p. 205](https://digitalassets.lib.berkeley.edu/math/ucb/text/math_s3_v2_article-12.pdf#page=11),
  give the normal characterization for a nondegenerate parent with finite second moment and
  credit Laha (1953) for sufficiency. The centered sum of squares has coefficient matrix
  with trace $n-1$ and sum of entries zero, as that theorem requires.
- Aït Aoudia, Marchand and Perron, *Linear forms, quadratic forms and the normal distribution*,
  [§1, (1.1)–(1.2), p. 2, and Example 1, p. 4](https://www.usherbrooke.ca/mathematiques/fileadmin/sites/mathematiques/documents/Recherche/Publications/Rapports_de_recherche/rr103.pdf#page=4),
  specialize the Fourier criterion to sample variance and mean. Here conditional expectation
  is taken with respect to the sum, the factor is $n-1$ for the unnormalized dispersion, and
  the conclusion identifies the law also when $v=0$. -/
public theorem gaussianReal_of_condExp_sumSqDev {n : ℕ} (hn : 2 ≤ n) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (hμ : MemLp id 2 μ) (v : ℝ≥0)
    (h : let P := Measure.pi (fun _ : Fin n ↦ μ)
         let T := fun x : Fin n → ℝ ↦ ∑ i, x i
         let Q := fun x : Fin n → ℝ ↦ ∑ i, (x i - T x / n) ^ 2
         P[Q | MeasurableSpace.comap T inferInstance] =ᵐ[P] fun _ ↦ ((n - 1 : ℕ) : ℝ) * v) :
    μ = gaussianReal (∫ x, x ∂μ) v := by
  let P := law n μ
  let T : (Fin n → ℝ) → ℝ := total
  let Q : (Fin n → ℝ) → ℝ := dev
  let m := MeasurableSpace.comap T inferInstance
  have hm : Measurable[MeasurableSpace.pi] T :=
    Finset.measurable_sum univ (fun i _ ↦ measurable_pi_apply i)
  have hm' : m ≤ MeasurableSpace.pi := hm.comap_le
  have hi (i : Fin n) : MemLp (fun x : Fin n → ℝ ↦ x i) 2 P :=
    hμ.comp_measurePreserving (measurePreserving_eval (fun _ ↦ μ) i)
  have hT : MemLp T 2 P := memLp_finsetSum univ (fun i _ ↦ hi i)
  have hQ : Integrable Q P := by
    apply integrable_finsetSum; intro i _
    simpa only [Pi.sub_apply, div_eq_inv_mul] using
      ((hi i).sub (hT.const_mul (n : ℝ)⁻¹)).integrable_sq
  apply gaussianReal_of_sumSqDev_fourier hn μ hμ v; intro t
  let g := fun x ↦ phase t (T x)
  have hg : Measurable[m] g := (show Measurable (phase t) by unfold phase; fun_prop).comp
    (measurable_iff_comap_le.2 le_rfl : Measurable[m] T)
  have hprod : Integrable (Q • g) P := hQ.smul_bdd 1 (hg.mono hm' le_rfl).aestronglyMeasurable
    (ae_of_all _ fun x ↦ by dsimp [g, phase]; rw [← ofReal_mul, norm_exp_ofReal_mul_I])
  have pull := condExp_smul_of_aestronglyMeasurable_right hQ hprod hg.aestronglyMeasurable
  have he : P[Q • g | m] =ᵐ[P] fun x ↦ (((n - 1 : ℕ) : ℝ) * v) • g x := by
    filter_upwards [pull, h] with x hx hx'; exact hx.trans (congrArg (· • g x) hx')
  simp_rw [← Complex.ofReal_sum]; change (∫ x, (Q • g) x ∂P) = _
  rw [← integral_condExp hm', integral_congr_ae he, integral_smul, Complex.real_smul]
  push_cast; congr 1
  exact int_phase_total n μ t

end ProbabilityTheory.Geary
