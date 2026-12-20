/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Independence.CharacteristicFunction
import MathlibExt.Analysis.SpecialFunctions.ContinuousMultiplicativeFunctionalEqExp
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.Tactic

/-!
# The Herschel–Maxwell characterization

Spherical symmetry makes the characteristic function radial. Independence of the projections
on just two orthogonal unit directions then makes its radial profile multiplicative under
addition of squared lengths. Continuity determines the profile without moment assumptions.
-/

noncomputable section
open MeasureTheory Complex Set Filter
open scoped RealInnerProductSpace Topology NNReal
namespace ProbabilityTheory.HerschelMaxwell

-- A continuous, multiplicative profile on squared radii is exponential. The possibility of
-- a zero is excluded by subdivision at the origin, not by taking logarithms at unknown zeros.
open MathlibExt.Analysis.SpecialFunctions.ContinuousMultiplicativeFunctionalEqExpWanted
  (exists_eq_exp_mul_of_map_add_eq_mul) in
private lemma exponential_profile {g : ℝ → ℝ} (hc : Continuous g) (h0 : g 0 = 1)
    (hm : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → g (x + y) = g x * g y) :
    ∀ x : ℝ, 0 ≤ x → g x = Real.exp (Real.log (g 1) * x) := by
  have hn (n : ℕ) (x : ℝ) (hx : 0 ≤ x) : g (n * x) = g x ^ n := by
    induction n with
    | zero => simpa using h0
    | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, hm _ _ (by positivity) hx, ih, pow_succ]
  have hp (x : ℝ) (hx : 0 ≤ x) : 0 < g x := by
    have ht := hc.continuousAt.tendsto.comp (tendsto_const_div_atTop_nhds_zero_nat x)
    have ev := ht.eventually (lt_mem_nhds (show 0 < g 0 by rw [h0]; norm_num))
    obtain ⟨n, h, hn'⟩ := (ev.and (eventually_ge_atTop 1)).exists
    have hne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have hpow := hn n (x / n) (by positivity); rw [mul_div_cancel₀ x hne] at hpow
    exact hpow ▸ pow_pos h _
  -- Extend the positive half-line profile before using the full-line exponential theorem.
  let f (x : ℝ) := g (max x 0) / g (max (-x) 0)
  have nz (x : ℝ) := (hp (max x 0) (le_max_right ..)).ne'
  have fc : Continuous f := (hc.comp (continuous_id.max continuous_const)).div
    (hc.comp (continuous_neg.max continuous_const)) (fun x => nz (-x))
  have fpos {x : ℝ} (hx : 0 ≤ x) : f x = g x := by
    simp [f, max_eq_left hx, max_eq_right (neg_nonpos.mpr hx), h0]
  have fmul (x y : ℝ) : f x * f y = f (x + y) := by
    have eq : max x 0 + max y 0 + max (-(x + y)) 0 =
        max (-x) 0 + max (-y) 0 + max (x + y) 0 := by
      linarith [max_zero_sub_max_neg_zero_eq_self x, max_zero_sub_max_neg_zero_eq_self y,
        max_zero_sub_max_neg_zero_eq_self (x + y)]
    have H := congrArg g eq
    have nn (t : ℝ) : 0 ≤ max t 0 := le_max_right _ _
    rw [hm _ _ (add_nonneg (nn x) (nn y)) (nn _), hm _ _ (nn x) (nn y),
      hm _ _ (add_nonneg (nn (-x)) (nn (-y))) (nn _), hm _ _ (nn (-x)) (nn (-y))] at H
    dsimp [f]; field_simp [nz]; linear_combination H
  have fnz : f ≠ 0 := by
    intro hf; have H := congrFun hf 0; simp [fpos le_rfl, h0] at H
  obtain ⟨c, he⟩ := exists_eq_exp_mul_of_map_add_eq_mul fmul fc fnz
  have one : Real.log (g 1) = c := by rw [← fpos zero_le_one, he, mul_one, Real.log_exp]
  intro x hx; rw [← fpos hx, he, one]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private lemma char_map (μ : Measure E) (g : E ≃ₗᵢ[ℝ] E) (t : E) :
    charFun (μ.map g) t = charFun μ (g.symm t) := by
  rw [charFun_apply, integral_map g.continuous.measurable.aemeasurable (by fun_prop), charFun_apply]
  simp_rw [g.inner_map_eq_flip]

private lemma radial_of_invariant (μ : Measure E) (hi : ∀ g : E ≃ₗᵢ[ℝ] E, μ.map g = μ) :
    (charFun μ).IsRadial := by
  apply (Function.isRadial_iff_comp_linearIsometryEquiv _).2; intro g; funext x
  simpa [hi] using (char_map μ g.symm x).symm

omit [FiniteDimensional ℝ E] in
private lemma orth_factor_iff (μ : Measure E) [IsProbabilityMeasure μ] (u v : E) :
    IndepFun (fun x ↦ ⟪x, u⟫) (fun x ↦ ⟪x, v⟫) μ ↔
      ∀ s t : ℝ, charFun μ (s • u + t • v) = charFun μ (s • u) * charFun μ (t • v) := by
  rw [indepFun_iff_charFun_prod (by fun_prop) (by fun_prop)]
  have eq (s t : ℝ) : charFun (μ.map (fun x ↦ WithLp.toLp 2 (⟪x, u⟫, ⟪x, v⟫)))
        (WithLp.toLp 2 (s, t)) = charFun μ (s • u + t • v) := by
    rw [charFun_apply, charFun_apply, integral_map (by fun_prop) (by fun_prop)]
    simp only [WithLp.prod_inner_apply, inner_add_right, real_inner_smul_right,
      Real.inner_apply, real_inner_comm, mul_comm]
  have axis (x : E) (t : ℝ) : charFun (μ.map (fun y ↦ ⟪y, x⟫)) t = charFun μ (t • x) := by
    rw [charFun_apply_real, charFun_apply, integral_map (by fun_prop) (by fun_prop)]
    simp only [real_inner_smul_right, Complex.ofReal_mul, mul_comm]
  constructor
  · intro h s t; simpa only [eq, WithLp.ofLp_toLp, axis] using h (WithLp.toLp 2 (s, t))
  · intro h w; exact (eq w.ofLp.1 w.ofLp.2).trans (by rw [h, axis, axis])

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma pythagoras {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (ho : ⟪u, v⟫ = 0) (s t : ℝ) :
    ‖s • u + t • v‖ ^ 2 = s ^ 2 + t ^ 2 := by
  rw [sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _
    (by simp [real_inner_smul_left, real_inner_smul_right, ho] : ⟪s • u, t • v⟫ = 0)]
  simp [norm_smul, hu, hv, ← sq, sq_abs]

private lemma gaussian_profile (μ : Measure E) [IsProbabilityMeasure μ] {u v : E}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (ho : ⟪u, v⟫ = 0) (hr : (charFun μ).IsRadial)
    (hi : IndepFun (fun x ↦ ⟪x, u⟫) (fun x ↦ ⟪x, v⟫) μ) :
    ∃ a : ℝ≥0, ∀ t, charFun μ t = cexp (-(a : ℂ) * (‖t‖ : ℂ) ^ 2 / 2) := by
  let g (r : ℝ) := (charFun μ (Real.sqrt r • u)).re
  have hc : Continuous g := Complex.continuous_re.comp
    (continuous_charFun.comp (Real.continuous_sqrt.smul continuous_const))
  have h0 : g 0 = 1 := by simp [g]
  have realcf (t : E) : ((charFun μ t).re : ℂ) = charFun μ t := by
    have h := hr (a := -t) (b := t) (norm_neg t)
    rw [charFun_neg] at h
    simpa [Complex.conj_eq_iff_im.1 h] using Complex.re_add_im (charFun μ t)
  have radial (t : E) : charFun μ t = (g (‖t‖ ^ 2) : ℂ) := by
    dsimp [g]; rw [realcf]; apply hr; simp [norm_smul, hu, Real.sqrt_sq (norm_nonneg _)]
  have atAxis (r : ℝ) (h : 0 ≤ r) (e : E) (hne : ‖e‖ = 1) :
      charFun μ (Real.sqrt r • e) = (g r : ℂ) := by
    rw [radial]; simp [norm_smul, hne, abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt h]
  have mul (r s : ℝ) (hr' : 0 ≤ r) (hs : 0 ≤ s) : g (r + s) = g r * g s := by
    have H := (orth_factor_iff μ u v).mp hi (Real.sqrt r) (Real.sqrt s)
    rw [atAxis r hr' u hu, atAxis s hs v hv, radial, pythagoras hu hv ho,
      Real.sq_sqrt hr', Real.sq_sqrt hs] at H
    exact_mod_cast H
  have hle : g 1 ≤ 1 := (Complex.re_le_norm _).trans (norm_charFun_le_one _)
  let a : ℝ≥0 := ⟨-2 * Real.log (g 1), by nlinarith [Real.log_nonpos (by
    have H := exponential_profile hc h0 mul 1 zero_le_one; rw [H]; positivity) hle]⟩
  refine ⟨a, fun t ↦ ?_⟩
  rw [radial, exponential_profile hc h0 mul _ (sq_nonneg _), Complex.ofReal_exp]
  congr 1; change _ = -(((-2 * Real.log (g 1) : ℝ) : ℂ)) * (‖t‖ : ℂ) ^ 2 / 2; push_cast; ring

private lemma scaled_char {a : ℝ} (ha : 0 ≤ a) (t : E) :
    charFun ((stdGaussian E).map (Real.sqrt a • ·)) t =
      cexp (-(a : ℂ) * (‖t‖ : ℂ) ^ 2 / 2) := by
  rw [charFun_map_smul, charFun_stdGaussian, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  congr 1; norm_cast; rw [mul_pow, Real.sq_sqrt ha]; ring

/-- **Herschel–Maxwell from a single independent pair of projections.**
Let a probability law on a finite-dimensional real inner-product space be invariant under
all orthogonal transformations. For any two orthogonal unit directions, the corresponding
scalar projections are independent if and only if the entire law is a centred spherical
Gaussian. The scale may be zero, and no density or moment assumptions are required.

Sources:
- Baba, Shibata and Sibuya (2004), Theorem 3, as stated by Rossell and Zwiernik in
  [§2.2, Proposition 2.5, p. 6](https://arxiv.org/pdf/2004.13779v2#page=6): taking the conditioning
  set empty gives Gaussianity of the whole elliptical vector from one independent coordinate pair.
  That account assumes positive-definite scatter and a finite, positive second radial moment (pp.
  2, 5).
- S. Mukherjee,
  [§§2–3, Theorems 2.1, 2.2 and 3.2, pp. 2–3](https://arxiv.org/pdf/1701.02228v1#page=2): spherical
  marginals agree, one marginal determines the radial characteristic function, and independence in
  the plane forces centred normal marginals, including variance zero.
  [§4, p. 3, and §5, p. 4](https://arxiv.org/pdf/1701.02228v1#page=3) gives the
  characteristic-function equation and discusses positivity and its direct solution. Here the plane
  of a fixed orthonormal pair determines the full law; the continuous exponential equation gives
  the scaled-Gaussian measure without assuming moments and includes the point mass. -/
public theorem indepFun_projections_iff_scaled_stdGaussian (μ : Measure E) [IsProbabilityMeasure μ]
    (hμ : ∀ g : E ≃ₗᵢ[ℝ] E, μ.map g = μ) (u v : E) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (ho : ⟪u, v⟫ = 0) :
    IndepFun (fun x ↦ ⟪x, u⟫) (fun x ↦ ⟪x, v⟫) μ ↔
      ∃ a : ℝ≥0, μ = (stdGaussian E).map (Real.sqrt (a : ℝ) • ·) := by
  constructor
  · intro hi; obtain ⟨a, ha⟩ := gaussian_profile μ hu hv ho (radial_of_invariant μ hμ) hi
    exact ⟨a, Measure.ext_of_charFun (funext fun t ↦ (ha t).trans (scaled_char a.2 t).symm)⟩
  · rintro ⟨a, ha⟩; apply (orth_factor_iff μ u v).2; intro s t
    have cf (z : E) : charFun μ z = cexp (-(a : ℂ) * (‖z‖ : ℂ) ^ 2 / 2) := by
      rw [ha]; exact scaled_char a.2 z
    simp only [cf]; rw [← exp_add]; congr 1
    have H := congrArg ((↑) : ℝ → ℂ) (pythagoras hu hv ho s t)
    push_cast at H; rw [H]; simp [norm_smul, hu, hv, Real.norm_eq_abs, ← ofReal_pow]; ring

/-- **Herschel–Maxwell characterization of product laws.**
A product of at least two real probability laws, viewed on Euclidean space, is invariant under
all orthogonal transformations exactly when all its factors are the same centred normal law.
The conclusion includes the common point mass at zero; the factors need not be assumed
identical, symmetric, or integrable in advance.

Sources:
- Kelker (1970), as stated by Rossell and Zwiernik in
  [§2.2, Lemmas 2.2 and 2.4, p. 6](https://arxiv.org/pdf/2004.13779v2#page=6): a Gaussian marginal
  determines Gaussianity of the elliptical vector, and under diagonal scatter its components are
  independent exactly in the Gaussian case. Their standing assumptions are positive-definite
  scatter and a finite, positive second radial moment.
- S. Mukherjee, [§1, p. 1](https://arxiv.org/pdf/1701.02228v1#page=1), for the statement with
  any number of independent components, and
  [§§2–3, Theorems 2.1, 2.2 and 3.2, pp. 2–3](https://arxiv.org/pdf/1701.02228v1#page=2), for
  equality of the spherical marginals, their radial characteristic function and the planar
  moment-free characterization, including variance zero.
- Historical density arguments: J. F. W. Herschel, *Quetelet on Probabilities* (1850),
  [1857 reprint, pp. 398–399](https://archive.org/details/essaysfromedinbu00hersiala/page/398/mode/2up),
  for planar errors; J. C. Maxwell, *Illustrations of the Dynamical Theory of Gases* (1860),
  [Proposition IV, reprint pp. 380–381](https://archive.org/details/scientificpapers01maxwuoft/page/380/mode/2up),
  for three velocity components. -/
public theorem invariant_product_iff_common_gaussian {ι : Type*} [Fintype ι] [Nontrivial ι]
    (ν : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)] :
    let M := (Measure.pi ν).map (WithLp.toLp 2)
    (∀ g : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι, M.map g = M) ↔
      ∃ a : ℝ≥0, ∀ i, ν i = gaussianReal 0 a := by
  classical
  intro M
  let axis (i : ι) (r : ℝ) := EuclideanSpace.single i r
  have val (i : ι) (r : ℝ) (j : ι) : (axis i r).ofLp j = if j = i then r else 0 :=
    PiLp.single_apply ..
  have size (i : ι) (r : ℝ) : ‖axis i r‖ = |r| := PiLp.norm_single ..
  have axisCF (i : ι) (r : ℝ) : charFun M (axis i r) = charFun (ν i) r := by
    rw [charFun_pi, Finset.prod_eq_single_of_mem i (Finset.mem_univ i)
      (fun j _ hj ↦ by simp [val, hj])]; simp [val]
  constructor
  · intro hi; obtain ⟨i, j, hij⟩ := exists_pair_ne ι
    have factor := (orth_factor_iff M (axis i 1) (axis j 1)).2 (fun s t ↦ by
      simp only [M, charFun_pi, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, val]
      rw [← Finset.prod_mul_distrib]; apply Finset.prod_congr rfl; intro k _
      by_cases hk : k = i
      · subst k; simp [hij]
      · simp [hk])
    have orth : ⟪axis i 1, axis j 1⟫ = 0 := by
      rw [show axis j 1 = EuclideanSpace.single j 1 by rfl, EuclideanSpace.inner_single_right, val]
      simp [hij.symm]
    obtain ⟨a, ha⟩ := gaussian_profile M (u := axis i 1) (v := axis j 1)
      (by simp [size]) (by simp [size]) orth (radial_of_invariant M hi) factor
    refine ⟨a, fun k ↦ Measure.ext_of_charFun (funext fun r ↦ ?_)⟩
    rw [← axisCF, ha, size, charFun_gaussianReal]; simp [← ofReal_pow]; ring_nf
  · rintro ⟨a, ha⟩
    have cf (t : EuclideanSpace ℝ ι) : charFun M t = cexp (-(a : ℂ) * (‖t‖ : ℂ) ^ 2 / 2) := by
      rw [charFun_pi]
      simp only [ha, charFun_gaussianReal, ofReal_zero, mul_zero, zero_mul, zero_sub,
        ← exp_sum]; congr 1
      rw [← ofReal_pow, EuclideanSpace.real_norm_sq_eq, ofReal_sum]; push_cast
      simp [Finset.mul_sum, Finset.sum_div, Finset.sum_neg_distrib, neg_mul, neg_div]
    intro g; apply Measure.ext_of_charFun; funext t; rw [char_map, cf, cf, g.symm.norm_map]

end ProbabilityTheory.HerschelMaxwell
