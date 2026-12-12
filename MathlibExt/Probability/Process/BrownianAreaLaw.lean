/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import MathlibExt.Probability.ItoRiemannSums
import MathlibExt.Probability.ItoFormula
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.Tactic

/-!
# Signed area under Brownian motion

Weighted independent increments on a uniform grid are Gaussian. Their variances are Riemann
sums, and pathwise integration by parts identifies their limit with the ordinary time integral,
not a stochastic integral with a random integrand. Subtracting half the elapsed time times
the terminal velocity gives an independent Gaussian residual. A volume-preserving change of
coordinates then gives the transition density from arbitrary deterministic initial data.
-/

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped NNReal ENNReal ProbabilityTheory Interval

namespace ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- **Signed Brownian area.** The position accumulated by integrating a velocity path $B$
from zero to time $T$ is $A_T=\int_0^T B_u\,du$.

Source: Groeneboom, Jongbloed and Wellner, *Integrated Brownian Motion, Conditioned to Be
Positive*, [§1, pp. 1283–1284](https://repository.tudelft.nl/file/File_a8f692e3-5b84-45b1-b9ef-db310b003c73?preview=1#page=1),
for the unconditioned process before killing or conditioning. -/
@[expose] public noncomputable def brownianArea (B : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (ω : Ω) : ℝ :=
  ∫ u in (0 : ℝ)..T, B u.toNNReal ω

namespace BrownianArea

private noncomputable def grid (T : ℝ≥0) (n k : ℕ) : ℝ≥0 := T * k / n
private lemma real_grid (T : ℝ≥0) (n k : ℕ) : (grid T n k : ℝ) = (T : ℝ) * k / n := by
  simp [grid]

private lemma finite_law (hB : IsBrownianReal B P) (T : ℝ≥0) (g : ℝ → ℝ) (n : ℕ) :
    HasLaw (fun ω ↦ ∑ k ∈ Finset.range n,
      g (grid T n k) * (B (grid T n (k + 1)) ω - B (grid T n k) ω))
      (gaussianReal 0 (∑ k ∈ Finset.range n, g (grid T n k) ^ 2 * ((T : ℝ) / n)).toNNReal) P := by
  have : IsProbabilityMeasure P := (hB.hasLaw_eval 0).isProbabilityMeasure
  let t (i : Fin (n + 1)) := grid T n i
  let D (i : Fin n) := B (t i.succ) - B (t i.castSucc)
  let c (i : Fin n) := g (grid T n i)
  let X (i : Fin n) (ω : Ω) := c i * D i ω
  have hmono : Monotone t := by intro i j hij; dsimp [t, grid]; gcongr; exact_mod_cast hij
  have hi := (hB.hasIndepIncrements n t hmono).comp (fun i (x : ℝ) ↦ c i * x) (by fun_prop)
  have hD (i : Fin n) : HasLaw (D i) (gaussianReal 0 (T / n)) P := by
    have h := hB.hasLaw_sub (t i.succ) (t i.castSucc)
    have he : nndist (t i.succ).val (t i.castSucc).val = T / n := by
      apply NNReal.eq; rw [coe_nndist, Real.dist_eq, abs_of_nonneg (sub_nonneg.2
        (show (t i.castSucc).val ≤ (t i.succ).val from hmono i.castSucc_le_succ))]
      change (grid T n (i.val + 1) : ℝ) - (grid T n i.val : ℝ) = ((T / n : ℝ≥0) : ℝ)
      simp only [real_grid, Nat.cast_add_one, NNReal.coe_div, NNReal.coe_natCast]; ring
    rwa [he] at h
  have hl (i) := gaussianReal_const_mul (hD i) (c i)
  have hX (i) : HasGaussianLaw (X i) P := (hl i).hasGaussianLaw
  have hind : iIndepFun X P := hi
  have hG := hind.hasGaussianLaw_fun_sum hX
  have hvar : variance (fun ω ↦ ∑ i, X i ω) P = ∑ i, (c i) ^ 2 * ((T : ℝ) / n) := by
    rw [show (fun ω ↦ ∑ i, X i ω) = ∑ i, X i by funext ω; simp]
    rw [IndepFun.variance_sum (fun i _ ↦ (hX i).memLp_two) (fun _ _ _ _ h ↦ hind.indepFun h)]
    apply Finset.sum_congr rfl; intro i _
    rw [show variance (X i) P = _ from (hl i).variance_eq, variance_id_gaussianReal]; simp
  simp only [Finset.sum_range]
  change HasLaw (fun ω ↦ ∑ i, X i ω) (gaussianReal 0 _) P
  refine ⟨hG.aemeasurable, ?_⟩
  rw [hG.map_eq_gaussianReal, hvar, integral_finsetSum _ (fun i _ ↦ (hX i).integrable)]
  have hz (i) : (∫ ω, X i ω ∂P) = 0 := by
    rw [show (∫ ω, X i ω ∂P) = _ from (hl i).integral_eq]; simp [integral_id_gaussianReal]
  simp [hz, c]

private lemma limit_law {X : ℕ → Ω → ℝ} {Y : Ω → ℝ} {v : ℕ → ℝ} {w : ℝ} [IsProbabilityMeasure P]
    (hl : ∀ n, HasLaw (X n) (gaussianReal 0 (v n).toNNReal) P)
    (hY : ∀ᵐ ω ∂P, Tendsto (fun n ↦ X n ω) atTop (𝓝 (Y ω))) (hv : Tendsto v atTop (𝓝 w)) :
    HasLaw Y (gaussianReal 0 w.toNNReal) P := by
  have hm := aemeasurable_of_tendsto_metrizable_ae atTop (fun n ↦ (hl n).aemeasurable) hY
  refine ⟨hm, Measure.ext_of_charFun (funext fun u ↦ ?_)⟩
  have hd := (tendstoInDistribution_of_ae_tendsto
    (fun n ↦ (hl n).aemeasurable) hm hY).tendsto_charFun u
  simp_rw [(hl _).map_eq, charFun_gaussianReal] at hd
  rw [charFun_gaussianReal]; apply tendsto_nhds_unique hd
  exact (show Continuous (fun r : ℝ ↦ Complex.exp ((u : ℂ) * 0 * Complex.I -
    (((r.toNNReal : ℝ≥0) : ℝ) : ℂ) * (u : ℂ) ^ 2 / 2)) by fun_prop).continuousAt.tendsto.comp hv

private lemma functional_law (hB : IsBrownianReal B P) (T : ℝ≥0) (g : ℝ → ℝ) (hg : ContDiff ℝ 1 g) :
    HasLaw (fun ω ↦ g T * B T ω - ∫ u in (0 : ℝ)..T, deriv g u * B u.toNNReal ω)
      (gaussianReal 0 (∫ u in (0 : ℝ)..T, (g u) ^ 2).toNNReal) P := by
  have : IsProbabilityMeasure P := (hB.hasLaw_eval 0).isProbabilityMeasure
  refine limit_law (fun n ↦ finite_law hB T g n) ?_ ?_
  · filter_upwards [hB.cont, hB.eval_zero_ae_eq_zero] with ω hc h0
    have h := tendsto_sum_mul_sub_uniform (t := (T : ℝ)) hg (hc.comp continuous_real_toNNReal) T.2
    have ht (n k : ℕ) : ((T : ℝ) * k / n).toNNReal = grid T n k := by
      rw [← real_grid, Real.toNNReal_coe]
    have ht' (n k : ℕ) : ((T : ℝ) * (k + 1 : ℝ) / n).toNNReal = grid T n (k + 1) := by
      simpa only [Nat.cast_add_one] using ht n (k + 1)
    simpa only [Function.comp_apply, Real.toNNReal_zero, h0, mul_zero, sub_zero, Real.toNNReal_coe,
      ht, ht', real_grid] using h
  · simpa only [Pi.pow_apply, real_grid] using
      tendsto_sum_riemann_uniform (t := (T : ℝ)) (hg.continuous.pow 2) T.2

private lemma int_affine_sq (a b t : ℝ) : (∫ u in (0 : ℝ)..t, (a * (t - u) + b) ^ 2) =
    a ^ 2 * t ^ 3 / 3 + a * b * t ^ 2 + b ^ 2 * t := by
  let F (x : ℝ) := (a * t + b) ^ 2 * x - a * (a * t + b) * x ^ 2 + a ^ 2 * x ^ 3 / 3
  have hd (x : ℝ) : HasDerivAt F ((a * (t - x) + b) ^ 2) x := by
    dsimp only [F]; convert (((hasDerivAt_id x).const_mul ((a * t + b) ^ 2)).sub
      (((hasDerivAt_id x).pow 2).const_mul (a * (a * t + b)))).add
        ((((hasDerivAt_id x).pow 3).const_mul (a ^ 2)).div_const 3) using 1
    all_goals first | rfl | (simp; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hd x) (Continuous.intervalIntegrable
    (show Continuous (fun u : ℝ ↦ (a * (t - u) + b) ^ 2) by fun_prop) _ _)]
  dsimp [F]; ring

private lemma projection (hB : IsBrownianReal B P) (T : ℝ≥0) (a b : ℝ) :
    HasLaw (fun ω ↦ a * brownianArea B T ω + b * B T ω)
      (gaussianReal 0 (a ^ 2 * (T : ℝ) ^ 3 / 3 + a * b * T ^ 2 + b ^ 2 * T).toNNReal) P := by
  let g (u : ℝ) := a * (T - u) + b
  have hd (u : ℝ) : deriv g u = -a := by
    simp [g]
  have h := functional_law hB T g (by dsimp [g]; fun_prop)
  rw [show (∫ u in (0 : ℝ)..T, g u ^ 2) = _ from int_affine_sq a b T] at h
  apply h.congr; exact ae_of_all _ fun ω ↦ by
    simp only [hd, intervalIntegral.integral_const_mul, g, sub_self, mul_zero, zero_add,
      brownianArea]; ring

private lemma product_law (hB : IsBrownianReal B P) (T : ℝ≥0) :
    HasLaw (fun ω ↦ (brownianArea B T ω - (T : ℝ) / 2 * B T ω, B T ω))
      ((gaussianReal 0 (T ^ 3 / 12)).prod (gaussianReal 0 T)) P := by
  let D := fun ω ↦ brownianArea B T ω - (T : ℝ) / 2 * B T ω
  let μ := gaussianReal 0 (T ^ 3 / 12)
  let ν := gaussianReal 0 T
  have : IsProbabilityMeasure P := (hB.hasLaw_eval T).isProbabilityMeasure
  have hA : AEMeasurable (brownianArea B T) P := by simpa using (projection hB T 1 0).aemeasurable
  have hpair : AEMeasurable (fun ω ↦ (D ω, B T ω)) P :=
    (hA.sub ((hB.aemeasurable T).const_mul _)).prodMk (hB.aemeasurable T)
  refine ⟨hpair, Measure.ext_of_charFunDual (funext fun L ↦ ?_)⟩
  let a := L (1, 0); let b := L (0, 1)
  have he (x y : ℝ) : L (x, y) = a * x + b * y := by
    rw [show (x, y) = x • ((1, 0) : ℝ × ℝ) + y • ((0, 1) : ℝ × ℝ) by ext <;> simp]
    rw [L.map_add, L.map_smul, L.map_smul]; simp only [smul_eq_mul, a, b]; ring
  have hp := projection hB T a (b - a * (T : ℝ) / 2)
  have hlin : (L ∘ (fun ω ↦ (D ω, B T ω))) = (fun ω ↦ a * brownianArea B T ω +
      (b - a * (T : ℝ) / 2) * B T ω) := by funext ω; rw [Function.comp_apply, he]; dsimp [D]; ring
  have hind : IndepFun (fun z : ℝ × ℝ ↦ a * z.1) (fun z ↦ b * z.2) (μ.prod ν) :=
    indepFun_prod (μ := μ) (ν := ν) (X := fun x ↦ a * x) (Y := fun y ↦ b * y)
      (by fun_prop) (by fun_prop)
  have hprod := gaussianReal_add_gaussianReal_of_indepFun hind
    (gaussianReal_const_mul (measurePreserving_fst (μ := μ) (ν := ν)).hasLaw a)
    (gaussianReal_const_mul (measurePreserving_snd (μ := μ) (ν := ν)).hasLaw b)
  have hvar : (a ^ 2 * (T : ℝ) ^ 3 / 3 + a * (b - a * T / 2) * T ^ 2 +
      (b - a * T / 2) ^ 2 * T).toNNReal =
      NNReal.mk (a ^ 2) (sq_nonneg _) * (T ^ 3 / 12) + NNReal.mk (b ^ 2) (sq_nonneg _) * T := by
    have hq : a ^ 2 * (T : ℝ) ^ 3 / 3 + a * (b - a * T / 2) * T ^ 2 + (b - a * T / 2) ^ 2 * T =
        a ^ 2 * (T ^ 3 / 12) + b ^ 2 * T := by ring
    have hnn : 0 ≤ a ^ 2 * ((T : ℝ) ^ 3 / 12) + b ^ 2 * T := by positivity
    rw [hq]; apply NNReal.eq; rw [Real.coe_toNNReal _ hnn]; push_cast; rfl
  have hL : P.map (L ∘ (fun ω ↦ (D ω, B T ω))) = (μ.prod ν).map L := by
    rw [hlin, hp.map_eq, ← show (fun z : ℝ × ℝ ↦ a * z.1) + (fun z : ℝ × ℝ ↦ b * z.2) =
        (L : ℝ × ℝ → ℝ) from
      funext (fun z : ℝ × ℝ ↦ (he z.1 z.2).symm), hprod, hvar]; simp
  have hm := congrArg (fun ρ : Measure ℝ ↦ charFun ρ 1) hL
  rw [← L.continuous.measurable.aemeasurable.map_map_of_aemeasurable hpair] at hm
  simpa only [charFun_map_eq_charFunDual_smul, one_smul] using hm

private noncomputable def shear (T : ℝ≥0) (x y : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (x + (T : ℝ) * y + T / 2 * z.2 + z.1, y + z.2)

private lemma shear_preserves (T : ℝ≥0) (x y : ℝ) :
    MeasurePreserving (shear T x y) (volume.prod volume) (volume.prod volume) := by
  let μ : Measure ℝ := volume
  have h := (measurePreserving_add_left μ y).skew_product
    (g := fun b (r : ℝ) ↦ x + (T : ℝ) * y + T / 2 * b + r) (by fun_prop)
    (ae_of_all _ fun b ↦ (measurePreserving_add_left μ (x + (T : ℝ) * y + T / 2 * b)).map_eq)
  have hswap : MeasurePreserving Prod.swap (μ.prod μ) (μ.prod μ) := Measure.measurePreserving_swap
  exact hswap.comp (h.comp hswap)

private lemma gauss_factors (t : ℝ≥0) (ht : t ≠ 0) (r b : ℝ) :
    gaussianPDF 0 (t ^ 3 / 12) r * gaussianPDF 0 t b = ENNReal.ofReal
      (√3 / (π * (t : ℝ) ^ 2) * exp (-(6 * r ^ 2 / (t : ℝ) ^ 3) - b ^ 2 / (2 * t))) := by
  have ht' : (0 : ℝ) < t := t.coe_pos.2 (pos_of_ne_zero ht)
  rw [gaussianPDF, gaussianPDF, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg ..)]
  congr 1
  simp only [gaussianPDFReal_def, NNReal.coe_div, NNReal.coe_pow, NNReal.coe_ofNat, sub_zero]
  rw [mul_mul_mul_comm, ← exp_add, ← mul_inv, ← Real.sqrt_mul (by positivity)]
  congr 1
  · have he : (2 * π * ((t : ℝ) ^ 3 / 12)) * (2 * π * t) = (π * (t : ℝ) ^ 2) ^ 2 / 3 := by ring
    rw [he, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (by positivity), inv_div]
  · apply congrArg Real.exp; field_simp; ring

end BrownianArea

/-- **Gaussian transition density of the Kolmogorov diffusion.** From initial position $x$
and velocity $y$, the free particle driven by a standard Brownian velocity has state
$(x+Ty+A_T,y+B_T)$ at time $T>0$. Its density at $(u,v)$ is
$$\frac{\sqrt{3}}{\pi T^2}\exp\!\left(-\frac{6}{T^3}
  \left(u-x-\frac{T}{2}(v+y)\right)^2-\frac{(v-y)^2}{2T}\right).$$

Source: Groeneboom, Jongbloed and Wellner, *Integrated Brownian Motion, Conditioned to Be
Positive*, [§1, (1.1)–(1.2), pp. 1283–1284](https://repository.tudelft.nl/file/File_a8f692e3-5b84-45b1-b9ef-db310b003c73?preview=1#page=1),
for the unconditioned transition density, expressed here by completing the square. -/
public theorem IsBrownianReal.kolmogorov_transition (hB : IsBrownianReal B P) {T : ℝ≥0}
    (hT : 0 < T) (x y : ℝ) :
    HasLaw (fun ω ↦ (x + (T : ℝ) * y + brownianArea B T ω, y + B T ω))
      (volume.withDensity fun z : ℝ × ℝ ↦ ENNReal.ofReal (√3 / (π * (T : ℝ) ^ 2) *
        exp (-(6 * (z.1 - x - T / 2 * (z.2 + y)) ^ 2 / (T : ℝ) ^ 3) -
          (z.2 - y) ^ 2 / (2 * T)))) P := by
  let F := BrownianArea.shear T x y
  let d (z : ℝ × ℝ) := ENNReal.ofReal (√3 / (π * (T : ℝ) ^ 2) *
    exp (-(6 * (z.1 - x - T / 2 * (z.2 + y)) ^ 2 / (T : ℝ) ^ 3) - (z.2 - y) ^ 2 / (2 * T)))
  have hp := BrownianArea.shear_preserves T x y
  have hf : Measurable F := hp.measurable
  have hd : Measurable d := by dsimp [d]; fun_prop
  have he (z : ℝ × ℝ) : gaussianPDF 0 (T ^ 3 / 12) z.1 * gaussianPDF 0 T z.2 = d (F z) := by
    rw [BrownianArea.gauss_factors T hT.ne']; dsimp [d, F, BrownianArea.shear]; ring_nf
  have hl : HasLaw F (volume.withDensity d)
      ((gaussianReal 0 (T ^ 3 / 12)).prod (gaussianReal 0 T)) := by
    refine ⟨hf.aemeasurable, ?_⟩
    rw [gaussianReal_of_var_ne_zero 0 (show T ^ 3 / 12 ≠ 0 by positivity),
      gaussianReal_of_var_ne_zero 0 hT.ne',
      prod_withDensity (measurable_gaussianPDF ..) (measurable_gaussianPDF ..)]
    apply Measure.ext; intro s hs
    rw [Measure.map_apply hf hs, withDensity_apply _ (hf hs), withDensity_apply _ hs]
    simp_rw [he]; exact hp.setLIntegral_comp_preimage hs hd
  apply (hl.comp (BrownianArea.product_law hB T)).congr
  exact ae_of_all _ fun ω ↦ by dsimp [F, BrownianArea.shear]; congr 1; ring

/-- **Integrated Brownian motion and its endpoint residual.** The signed area $A_T$ is
centered normal of variance $T^3/3$. The residual $A_T-(T/2)B_T$ is independent of $B_T$ and
has variance $T^3/12$ and mean zero, including the degenerate case $T=0$.

Source: Groeneboom, Jongbloed and Wellner, *Integrated Brownian Motion, Conditioned to Be
Positive*, [§1, (1.1), p. 1283](https://repository.tudelft.nl/file/File_a8f692e3-5b84-45b1-b9ef-db310b003c73?preview=1#page=1),
for the unconditioned transition density. The marginal law of the area, and the
independence and law of the endpoint residual, are not stated in the source and are proved
here. -/
public theorem IsBrownianReal.integrated_area_law (hB : IsBrownianReal B P) (T : ℝ≥0) :
    let D := fun ω ↦ brownianArea B T ω - (T : ℝ) / 2 * B T ω
    HasLaw (brownianArea B T) (gaussianReal 0 (T ^ 3 / 3)) P ∧
      HasLaw D (gaussianReal 0 (T ^ 3 / 12)) P ∧ IndepFun D (B T) P := by
  intro D
  have : IsProbabilityMeasure P := (hB.hasLaw_eval 0).isProbabilityMeasure
  have h := BrownianArea.product_law hB T
  have hd : HasLaw D (gaussianReal 0 (T ^ 3 / 12)) P := measurePreserving_fst.hasLaw.comp h
  refine ⟨?_, hd, (indepFun_iff_map_prod_eq_prod_map_map hd.aemeasurable (hB.aemeasurable T)).2 ?_⟩
  · have hv : (((T : ℝ) ^ 3 / 3).toNNReal) = T ^ 3 / 3 := by
      apply NNReal.eq; rw [Real.coe_toNNReal _ (by positivity)]; simp
    simpa [hv] using BrownianArea.projection hB T 1 0
  · rw [hd.map_eq, (hB.hasLaw_eval T).map_eq]; exact h.map_eq

private lemma area_increment_eq (hB : IsBrownianReal B P) (s h : ℝ≥0) :
    brownianArea (fun t ω ↦ B (s + t) ω - B s ω) h =ᵐ[P]
      fun ω ↦ brownianArea B (s + h) ω - brownianArea B s ω - (h : ℝ) * B s ω := by
  filter_upwards [hB.cont] with ω hc
  let f (u : ℝ) := B u.toNNReal ω
  have hf : Continuous f := hc.comp continuous_real_toNNReal
  have hi : (∫ u in (0 : ℝ)..h, B (s + u.toNNReal) ω - B s ω) =
      ∫ u in (0 : ℝ)..h, f (s + u) - B s ω := by
    apply intervalIntegral.integral_congr; intro u hu
    rw [Set.uIcc_of_le (show (0 : ℝ) ≤ h from h.2)] at hu
    have hu' : ((s : ℝ) + u).toNNReal = s + u.toNNReal := by
      rw [Real.toNNReal_add (show 0 ≤ (s : ℝ) from s.2) hu.1, Real.toNNReal_coe]
    dsimp only [f]; rw [hu']
  change (∫ u in (0 : ℝ)..h, B (s + u.toNNReal) ω - B s ω) = _
  have hfc : Continuous (fun u : ℝ ↦ f ((s : ℝ) + u)) :=
    hf.comp (continuous_const.add continuous_id)
  rw [hi, intervalIntegral.integral_sub (hfc.intervalIntegrable ..)
    (g := fun _ ↦ B s ω) (continuous_const.intervalIntegrable ..),
    intervalIntegral.integral_comp_add_left,
    intervalIntegral.integral_const, add_zero, sub_zero, smul_eq_mul]
  dsimp only [brownianArea, NNReal.coe_add]
  have he := intervalIntegral.integral_add_adjacent_intervals (μ := volume) (a := 0) (b := (s : ℝ))
    (c := (s : ℝ) + h) (hf.intervalIntegrable ..) (hf.intervalIntegrable ..)
  change _ = (∫ u in (0 : ℝ)..(s : ℝ) + h, f u) - (∫ u in (0 : ℝ)..s, f u) - _
  rw [← he]; ring

/-- **Position–velocity innovations are independent of the past.** Write
$A_t=\int_0^t B_u\,du$. For $s,h\ge0$, let $U=A_{s+h}-A_s-hB_s$ and $V=B_{s+h}-B_s$.
The pair $(U,V)$ is independent of the entire Brownian history through $s$, and
$(U-hV/2,V)$ has the product of centered Gaussian laws with variances $h^3/12$ and $h$.

Source: Groeneboom, Jongbloed and Wellner, *Integrated Brownian Motion, Conditioned to Be
Positive*, [§1, (1.1), p. 1283](https://repository.tudelft.nl/file/File_a8f692e3-5b84-45b1-b9ef-db310b003c73?preview=1#page=1),
for the free transition density. Independence of the increments from the past and their
product law are not stated in the source and are proved here. -/
public theorem IsBrownianReal.area_innovation (hB : IsBrownianReal B P) (s h : ℝ≥0) :
    let U (ω : Ω) := brownianArea B (s + h) ω - brownianArea B s ω - (h : ℝ) * B s ω
    let V (ω : Ω) := B (s + h) ω - B s ω
    IndepFun (fun ω ↦ (U ω, V ω)) (fun ω (t : Set.Iic s) ↦ B t ω) P ∧
      HasLaw (fun ω ↦ (U ω - (h : ℝ) / 2 * V ω, V ω))
        ((gaussianReal 0 (h ^ 3 / 12)).prod (gaussianReal 0 h)) P := by
  intro U V
  let Z (t : ℝ≥0) (ω : Ω) := B (s + t) ω - B s ω
  have ha := area_increment_eq hB s h
  let F (n : ℕ) (z : ℝ≥0 → ℝ) := ∑ k ∈ Finset.range n,
    z (BrownianArea.grid h n k) * ((h : ℝ) / n)
  let A (z : ℝ≥0 → ℝ) := limsup (fun n ↦ F n z) atTop
  have hAm : Measurable A := Measurable.limsup fun n ↦ Finset.measurable_fun_sum _
    (fun i _ ↦ (measurable_pi_apply _).mul measurable_const)
  have hA : (fun ω ↦ A (Z · ω)) =ᵐ[P] U := by
    filter_upwards [(hB.shift s).cont, ha] with ω hc he
    apply Eq.trans _ he; apply Tendsto.limsup_eq
    have hh := tendsto_sum_riemann_uniform (t := (h : ℝ)) (hc.comp continuous_real_toNNReal) h.2
    have ht (n k : ℕ) : ((h : ℝ) * k / n).toNNReal = BrownianArea.grid h n k := by
      rw [← BrownianArea.real_grid, Real.toNNReal_coe]
    simpa only [Function.comp_apply, ht, F, brownianArea] using hh
  refine ⟨?_, (BrownianArea.product_law (hB.shift s) h).congr ?_⟩
  · have hi := (hB.indepFun_shift s).comp (hAm.prodMk (measurable_pi_apply h)) measurable_id
    exact hi.congr (hA.mono fun ω he ↦ Prod.ext he rfl) .rfl
  · filter_upwards [ha] with ω he; exact Prod.ext (congrArg (· - (h : ℝ) / 2 * V ω) he.symm) rfl

end ProbabilityTheory
