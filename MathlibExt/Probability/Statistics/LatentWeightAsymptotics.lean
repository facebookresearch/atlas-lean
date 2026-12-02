/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.Bootstrap
public import MathlibExt.Probability.Statistics.FunctionalDelta
public import MathlibExt.Probability.Statistics.LatentWeight
public import MathlibExt.Probability.Statistics.MultinomialProportionsCLT

/-!
# Asymptotics of the plug-in exchangeable weight

Let `X 0, X 1, …` be independent random words with law `P` on `ι → 𝒳`, for finite `ι` and `𝒳`,
let `P̂_n` be the empirical distribution of the first `n` of them, and let `λ̂_n = λ_ℰ(P̂_n)` be
the plug-in estimator of the exchangeable weight `λ = λ_ℰ(P)`. Then `√n (λ̂_n - λ)` converges in
distribution to `∑_z |z| · min_{x ∈ C_z} Z x`, the sum over the orbits `z` of the words under the
permutations of the coordinates, where `C_z` is the set of minimizers of `P` in `z` and `Z` is the
multinomial Gaussian limit, the centred Gaussian vector with covariance `diag(P) - P Pᵀ`. When
every orbit has a unique minimizer the limit is a centred normal law, and the nonparametric
bootstrap of `√n (λ̂*_n - λ̂_n)` is consistent for almost every sequence of observations.

## Main definitions

* `empiricalDistribution x n`: the empirical distribution of `x 0, …, x (n - 1)` as an element
  of `StdSimplex ℝ α` (for `n = 0`, by convention, the point mass at `x 0`).

## Main results

* `latentWeight_empiricalDistribution_asymptotics`: the limit law of `√n (λ̂_n - λ)`, its
  normality when the minimizers are unique, and then the almost sure consistency of the
  bootstrap.

## Proof

The closed form `λ_ℰ(Q) = ∑_x min_{y ∈ [x]} Q y` (`latentWeight_exchangeableDistributions`)
extends to all vectors `v` of `EuclideanSpace ℝ (ι → 𝒳)` as `S v = ∑_x min_{y ∈ [x]} v y`. If
`2 * δ` is the least gap between distinct weights of `P`, a perturbation `u` with `|u x| < δ` for
every `x` moves every orbit minimum by the minimum of `u` over the minimizers of `P` in the orbit,
so `S (P + u) - S P = L_P u`, where `L_P u = ∑_z |z| · min_{x ∈ C_z} u x`. Hence `S` is Hadamard
directionally differentiable at `P` with derivative `L_P`, and the functional delta method
(`TendstoInDistribution.functional_delta_of_continuous`) applied to the central limit theorem for
the multinomial proportions (`multinomial_proportions_clt`) gives the limit law. When the
minimizers are unique, `L_P` is the linear functional `G ↦ ⟪c, G⟫` with `c x = |[x]|` at the
minimizers and `0` elsewhere, so the limit is a projection of a Gaussian vector; and `S` agrees
with `⟪c, ·⟫` near `P`, so it is strictly differentiable there. The almost sure bootstrap delta
method for the mean of the one-hot vectors of the observations
(`Bootstrap.ae_tendstoInDistribution_bootstrapVec_of_hasStrictFDerivAt`) then gives the bootstrap
statement, which transfers from the bootstrap world of the one-hot vectors to the resampling of
the observations themselves (`bootstrapMeasure`), as both give the statistic the same law at
every sample size.

## References

* A. Pearson and M. E. Lladser, *On contamination of symbolic datasets*,
  arXiv:2002.05592 (2020), Section 4 (Theorem 4.1, Corollary 4.2 and Corollary 4.5).
-/

@[expose] public section

open Finset Convexity MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace MathlibExt.Probability.Statistics.LatentWeight

/-! ### Empirical distributions -/

section Empirical

variable {α : Type*} [Fintype α] [DecidableEq α]

-- The empirical distribution of `x 0, …, x (n - 1)`; for `n = 0`, the point mass at `x 0`.
noncomputable def empiricalDistribution (x : ℕ → α) (n : ℕ) : StdSimplex ℝ α :=
  ofFun (fun a => (#{k ∈ range (max n 1) | x k = a} : ℝ) / (max n 1 : ℕ))
    (fun a => by positivity)
    (by
      rw [← Finset.sum_div, ← Nat.cast_sum,
        ← Finset.card_eq_sum_card_fiberwise fun k _ => mem_univ (x k), card_range]
      exact div_self (by positivity))

theorem weights_empiricalDistribution {x : ℕ → α} {n : ℕ} (hn : n ≠ 0) (a : α) :
    (empiricalDistribution x n).weights a = (#{k ∈ range n | x k = a} : ℝ) / n := by
  simp [empiricalDistribution, max_eq_left (Nat.one_le_iff_ne_zero.2 hn)]

-- The mean of the one-hot vectors of `x 0, …, x (n - 1)` has the empirical frequencies as
-- coordinates.
theorem ofLp_oneHotMean (x : ℕ → α) (n : ℕ) (a : α) :
    ((n : ℝ)⁻¹ • ∑ k ∈ range n, EuclideanSpace.basisFun α ℝ (x k)).ofLp a =
      (n : ℝ)⁻¹ * #{k ∈ range n | x k = a} := by
  simp [EuclideanSpace.basisFun_apply, Pi.single_apply, eq_comm]

theorem weights_empiricalDistribution_eq_oneHotMean {x : ℕ → α} {n : ℕ} (hn : n ≠ 0) (a : α) :
    (empiricalDistribution x n).weights a =
      ((n : ℝ)⁻¹ • ∑ k ∈ range n, EuclideanSpace.basisFun α ℝ (x k)).ofLp a := by
  rw [weights_empiricalDistribution hn, ofLp_oneHotMean, div_eq_inv_mul]

end Empirical

/-! ### The exchangeable weight as a function of the weights -/

section Functional

variable {ι 𝒳 : Type*}

section Instances

variable [Fintype ι] [DecidableEq ι] [Fintype 𝒳] [DecidableEq 𝒳]

-- The closed form `∑_x min_{y ∈ [x]} v y` of the exchangeable weight, for any vector `v`.
private noncomputable def orbitMinSum (v : EuclideanSpace ℝ (ι → 𝒳)) : ℝ :=
  ∑ x : ι → 𝒳, ⨅ y : coordOrbit x, v y

private theorem orbitMinSum_eq_latentWeight {v : EuclideanSpace ℝ (ι → 𝒳)}
    {Q : StdSimplex ℝ (ι → 𝒳)} (h : ∀ a, v a = Q.weights a) :
    orbitMinSum v = latentWeight (exchangeableDistributions ι 𝒳) Q := by
  rw [(latentWeight_exchangeableDistributions Q).1, orbitMinSum]
  simp_rw [h]

end Instances

-- The minimizers of `P` in an orbit `z`.
noncomputable def orbitMinimizers (P : StdSimplex ℝ (ι → 𝒳)) (z : Finset (ι → 𝒳)) :
    Finset (ι → 𝒳) :=
  z.filter fun x => P.weights x = ⨅ y : z, P.weights y

theorem mem_orbitMinimizers {P : StdSimplex ℝ (ι → 𝒳)} {z : Finset (ι → 𝒳)} {y : ι → 𝒳} :
    y ∈ orbitMinimizers P z ↔ y ∈ z ∧ P.weights y = ⨅ y : z, P.weights y :=
  mem_filter

theorem orbitMinimizers_subset (P : StdSimplex ℝ (ι → 𝒳)) (z : Finset (ι → 𝒳)) :
    orbitMinimizers P z ⊆ z :=
  filter_subset _ _

theorem orbitMinimizers_nonempty (P : StdSimplex ℝ (ι → 𝒳)) {z : Finset (ι → 𝒳)}
    (hz : z.Nonempty) : (orbitMinimizers P z).Nonempty := by
  obtain ⟨y, hy, h⟩ := exists_eq_finsetInf (f := fun y => P.weights y) hz
  exact ⟨y, mem_filter.2 ⟨hy, h⟩⟩

-- The limit functional `G ↦ ∑_z |z| · min_{x ∈ C_z} G x`, with `C_z` the minimizers of `P` in `z`.
private noncomputable def limitFun [Fintype ι] [DecidableEq ι] [Fintype 𝒳] [DecidableEq 𝒳]
    (P : StdSimplex ℝ (ι → 𝒳)) (G : EuclideanSpace ℝ (ι → 𝒳)) : ℝ :=
  ∑ z ∈ (univ : Finset (ι → 𝒳)).image coordOrbit, (#z : ℝ) * ⨅ x : orbitMinimizers P z, G x

-- Distinct values of a function on a finite type differ by at least `2 * δ`, for some `δ > 0`.
theorem exists_gap {α : Type*} [Finite α] (p : α → ℝ) :
    ∃ δ > 0, ∀ x y, p x < p y → 2 * δ ≤ p y - p x := by
  classical
  have := Fintype.ofFinite α
  let S : Finset ℝ :=
    ((univ ×ˢ univ).filter fun q : α × α => p q.1 < p q.2).image fun q => p q.2 - p q.1
  have hmem : ∀ x y, p x < p y → p y - p x ∈ S := fun x y hxy =>
    mem_image.2 ⟨(x, y), mem_filter.2 ⟨by simp, hxy⟩, rfl⟩
  by_cases hS : S.Nonempty
  · refine ⟨S.min' hS / 2, ?_, fun x y hxy => ?_⟩
    · obtain ⟨q, hq, hq'⟩ := mem_image.1 (S.min'_mem hS)
      have := (mem_filter.1 hq).2
      rw [← hq']
      linarith
    · have := S.min'_le _ (hmem x y hxy)
      linarith
  · exact ⟨1, one_pos, fun x y hxy => absurd ⟨_, hmem x y hxy⟩ hS⟩

-- Near `P`, the minimum over an orbit moves by the minimum of the perturbation over the
-- minimizers of `P` in the orbit.
theorem iInf_add_eq {P : StdSimplex ℝ (ι → 𝒳)} {δ : ℝ}
    (hδ : ∀ x y, P.weights x < P.weights y → 2 * δ ≤ P.weights y - P.weights x)
    {u : (ι → 𝒳) → ℝ} (hu : ∀ x, |u x| < δ) {z : Finset (ι → 𝒳)} (hz : z.Nonempty) :
    ⨅ y : z, (P.weights y + u y) = (⨅ y : z, P.weights y) + ⨅ y : orbitMinimizers P z, u y := by
  obtain ⟨y₁, hy₁, hu₁⟩ :=
    exists_eq_finsetInf (f := fun y => u y) (orbitMinimizers_nonempty P hz)
  have hy₁z := orbitMinimizers_subset P z hy₁
  have hPy₁ : P.weights y₁ = ⨅ y : z, P.weights y := (mem_filter.1 hy₁).2
  apply le_antisymm
  · calc ⨅ y : z, (P.weights y + u y) ≤ P.weights y₁ + u y₁ :=
          finsetInf_le (f := fun y => P.weights y + u y) hy₁z
      _ = _ := by rw [hPy₁, hu₁]
  · refine le_finsetInf (f := fun y => P.weights y + u y) hz fun y hy => ?_
    by_cases hPy : P.weights y = ⨅ y : z, P.weights y
    · have := finsetInf_le (s := orbitMinimizers P z) (f := fun y => u y)
        (mem_orbitMinimizers.2 ⟨hy, hPy⟩)
      rw [hPy]
      linarith
    · have hlt : (⨅ y : z, P.weights y) < P.weights y :=
        lt_of_le_of_ne (finsetInf_le (f := fun y => P.weights y) hy) (Ne.symm hPy)
      have hgap := hδ y₁ y (hPy₁ ▸ hlt)
      have h1 := (abs_lt.1 (hu y)).1
      have h2 := (abs_lt.1 (hu y₁)).2
      rw [← hu₁, ← hPy₁]
      linarith

section Instances

variable [Fintype ι] [DecidableEq ι] [Fintype 𝒳] [DecidableEq 𝒳]

private theorem orbitMinSum_add_sub {P : StdSimplex ℝ (ι → 𝒳)} {δ : ℝ}
    (hδ : ∀ x y, P.weights x < P.weights y → 2 * δ ≤ P.weights y - P.weights x)
    {u : EuclideanSpace ℝ (ι → 𝒳)} (hu : ∀ x, |u x| < δ) :
    orbitMinSum (WithLp.toLp 2 (fun x => P.weights x) + u) -
        orbitMinSum (WithLp.toLp 2 fun x => P.weights x) = limitFun P u := by
  simp only [orbitMinSum, WithLp.ofLp_add, Pi.add_apply]
  rw [← Finset.sum_sub_distrib]
  simp_rw [iInf_add_eq hδ (u := fun x => u x) hu (coordOrbit_nonempty _), add_sub_cancel_left]
  exact sum_comp_coordOrbit fun z => ⨅ y : orbitMinimizers P z, u y

private theorem limitFun_smul (P : StdSimplex ℝ (ι → 𝒳)) {t : ℝ} (ht : 0 ≤ t)
    (k : EuclideanSpace ℝ (ι → 𝒳)) : limitFun P (t • k) = t * limitFun P k := by
  simp only [limitFun, Finset.mul_sum, PiLp.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← Real.mul_iInf_of_nonneg ht]
  ring

theorem continuous_finsetInf_apply {κ : Type*} (s : Finset κ) :
    Continuous fun v : EuclideanSpace ℝ κ => ⨅ y : s, v y := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · exact (continuous_const (y := (0 : ℝ))).congr fun v => (Real.iInf_of_isEmpty _).symm
  · have : (fun v : EuclideanSpace ℝ κ => ⨅ y : s, v y) =
        fun v => s.inf' hs fun y => v y := funext fun v => finsetInf_eq_inf' hs
    rw [this]
    exact Continuous.finset_inf'_apply hs fun y _ =>
      (continuous_apply y).comp (PiLp.continuous_ofLp 2 _)

private theorem continuous_orbitMinSum : Continuous (orbitMinSum (ι := ι) (𝒳 := 𝒳)) :=
  continuous_finsetSum _ fun _ _ => continuous_finsetInf_apply _

private theorem continuous_limitFun (P : StdSimplex ℝ (ι → 𝒳)) : Continuous (limitFun P) :=
  continuous_finsetSum _ fun z _ =>
    continuous_const.mul (continuous_finsetInf_apply (orbitMinimizers P z))

-- The closed form is Hadamard directionally differentiable at `P`, with derivative `limitFun P`.
private theorem hasHadamardDerivWithinAt_orbitMinSum (P : StdSimplex ℝ (ι → 𝒳)) :
    HasHadamardDerivWithinAt orbitMinSum (limitFun P) Set.univ Set.univ
      (WithLp.toLp 2 fun x => P.weights x) := by
  obtain ⟨δ, hδ0, hδ⟩ := exists_gap fun x => P.weights x
  intro h _
  refine Tendsto.mono_left ?_ inf_le_left
  have h1 : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ t * (‖h‖ + 1) < δ := by
    refine (eventually_mem_nhdsWithin (s := Set.Ioi 0) (a := 0)).and ?_
    have hc : Tendsto (fun t : ℝ => t * (‖h‖ + 1)) (𝓝 0) (𝓝 0) := by
      simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).mul_const (‖h‖ + 1)
    exact (hc.eventually (gt_mem_nhds hδ0)).filter_mono nhdsWithin_le_nhds
  have h2 : ∀ᶠ k : EuclideanSpace ℝ (ι → 𝒳) in 𝓝 h, ‖k‖ < ‖h‖ + 1 :=
    (continuous_norm.tendsto h).eventually (gt_mem_nhds (lt_add_one ‖h‖))
  have hev : ∀ᶠ q : ℝ × EuclideanSpace ℝ (ι → 𝒳) in 𝓝[>] 0 ×ˢ 𝓝 h,
      limitFun P q.2 = q.1⁻¹ • (orbitMinSum ((WithLp.toLp 2 fun x => P.weights x) + q.1 • q.2) -
        orbitMinSum (WithLp.toLp 2 fun x => P.weights x)) := by
    filter_upwards [h1.prod_mk h2] with q hq
    obtain ⟨⟨ht0, htδ⟩, hk⟩ := hq
    have hu : ∀ x, |(q.1 • q.2) x| < δ := fun x => by
      calc |(q.1 • q.2) x| = q.1 * |q.2 x| := by
            simp [abs_mul, abs_of_pos ht0]
        _ ≤ q.1 * ‖q.2‖ :=
            mul_le_mul_of_nonneg_left (by simpa using PiLp.norm_apply_le q.2 x) ht0.le
        _ < δ := lt_of_le_of_lt (mul_le_mul_of_nonneg_left hk.le ht0.le) htδ
    rw [orbitMinSum_add_sub hδ hu, limitFun_smul P ht0.le, smul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ ht0.ne', one_mul]
  exact ((continuous_limitFun P).tendsto h |>.comp tendsto_snd).congr' hev

end Instances

end Functional

/-! ### The Gaussian limit -/

section Gaussian

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

-- `t ⬝ (diag p - p pᵀ) t = ∑ p t² - (∑ p t)²`.
theorem dotProduct_diagonal_sub_vecMulVec_mulVec (p t : κ → ℝ) :
    t ⬝ᵥ (Matrix.diagonal p - Matrix.vecMulVec p p).mulVec t =
      ∑ a, p a * t a ^ 2 - (∑ a, p a * t a) ^ 2 := by
  rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.vecMulVec_mulVec]
  simp only [dotProduct, Matrix.mulVec_diagonal, Pi.smul_apply, op_smul_eq_smul, smul_eq_mul]
  congr 1
  · exact Finset.sum_congr rfl fun a _ => by ring
  · rw [sq, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring

-- The projections of the multivariate Gaussian vector are centred real Gaussians.
theorem map_inner_multivariateGaussian {S : Matrix κ κ ℝ} (hS : S.PosSemidef)
    (t : EuclideanSpace ℝ κ) :
    (multivariateGaussian 0 S).map (fun G => inner ℝ t G) =
      gaussianReal 0 (t.ofLp ⬝ᵥ S.mulVec t.ofLp).toNNReal := by
  have h := IsGaussian.map_eq_gaussianReal (μ := multivariateGaussian 0 S) (innerSL ℝ t)
  have hfun : ⇑(innerSL ℝ t) = fun G => inner ℝ t G := funext fun G => innerSL_apply_apply ℝ t G
  rw [hfun] at h
  rw [h, integral_inner (f := fun G => G) IsGaussian.integrable_id t,
    integral_id_multivariateGaussian, inner_zero_right,
    ← covariance_self (by fun_prop), ← covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id,
    covarianceBilin_multivariateGaussian hS]

end Gaussian

section Coeff

variable {ι 𝒳 : Type*} [Fintype ι] [DecidableEq ι] [Fintype 𝒳] [DecidableEq 𝒳]

-- The coefficients `c a = |[a]|` on the minimizers of `P` in the orbits, `0` elsewhere.
private noncomputable def limitCoeff (P : StdSimplex ℝ (ι → 𝒳)) : EuclideanSpace ℝ (ι → 𝒳) :=
  WithLp.toLp 2 fun a => if a ∈ orbitMinimizers P (coordOrbit a) then (#(coordOrbit a) : ℝ) else 0

-- Sums against the coefficients, grouped by orbits.
private theorem sum_mul_limitCoeff (P : StdSimplex ℝ (ι → 𝒳)) {g : ℝ → ℝ} (hg : g 0 = 0)
    (f : (ι → 𝒳) → ℝ) :
    ∑ a, f a * g (limitCoeff P a) =
      ∑ z ∈ (univ : Finset (ι → 𝒳)).image coordOrbit, ∑ a ∈ orbitMinimizers P z, f a * g #z := by
  rw [sum_eq_sum_coordOrbit]
  refine Finset.sum_congr rfl fun z hz => ?_
  obtain ⟨x, -, rfl⟩ := mem_image.1 hz
  have hterm : ∀ a ∈ coordOrbit x, f a * g (limitCoeff P a) =
      if a ∈ orbitMinimizers P (coordOrbit x) then f a * g #(coordOrbit x) else 0 := by
    intro a ha
    simp only [limitCoeff, PiLp.toLp_apply, mem_coordOrbit_iff_coordOrbit_eq.1 ha]
    split_ifs <;> simp [hg]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
    Finset.inter_eq_right.2 (orbitMinimizers_subset P _)]

private theorem inner_limitCoeff (P : StdSimplex ℝ (ι → 𝒳)) (G : EuclideanSpace ℝ (ι → 𝒳)) :
    inner ℝ (limitCoeff P) G =
      ∑ z ∈ (univ : Finset (ι → 𝒳)).image coordOrbit, ∑ a ∈ orbitMinimizers P z, G a * #z := by
  have h := sum_mul_limitCoeff P (g := id) rfl fun a => G a
  simp only [id] at h
  rw [← h, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun a _ => by simp

variable {P : StdSimplex ℝ (ι → 𝒳)}

private theorem limitFun_eq_inner
    (hU : ∀ z ∈ (univ : Finset (ι → 𝒳)).image coordOrbit, #(orbitMinimizers P z) = 1)
    (G : EuclideanSpace ℝ (ι → 𝒳)) : limitFun P G = inner ℝ (limitCoeff P) G := by
  rw [inner_limitCoeff, limitFun]
  refine Finset.sum_congr rfl fun z hz => ?_
  obtain ⟨a, ha⟩ := Finset.card_eq_one.1 (hU z hz)
  rw [ha, Finset.sum_singleton, finsetInf_singleton (f := fun x => G x)]
  ring

private theorem sum_weights_mul_limitCoeff
    (hU : ∀ z ∈ (univ : Finset (ι → 𝒳)).image coordOrbit, #(orbitMinimizers P z) = 1)
    {g : ℝ → ℝ} (hg : g 0 = 0) :
    ∑ a, P.weights a * g (limitCoeff P a) =
      ∑ z ∈ (univ : Finset (ι → 𝒳)).image coordOrbit, (⨅ y : z, P.weights y) * g #z := by
  rw [sum_mul_limitCoeff P hg]
  refine Finset.sum_congr rfl fun z hz => ?_
  obtain ⟨a, ha⟩ := Finset.card_eq_one.1 (hU z hz)
  have hmem : a ∈ orbitMinimizers P z := ha ▸ mem_singleton_self a
  rw [ha, Finset.sum_singleton, (mem_orbitMinimizers.1 hmem).2]

end Coeff

/-! ### Laws of functions of a discrete observation -/

section Discrete

variable {κ : Type*} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem integral_comp_eq_sum {X₀ : Ω → κ} (hX : AEMeasurable X₀ μ) {p : κ → ℝ}
    (hp : ∀ a, μ.real {ω | X₀ ω = a} = p a) (h : κ → ℝ) :
    ∫ ω, h (X₀ ω) ∂μ = ∑ a, p a * h a := by
  rw [← integral_map hX (Measurable.of_discrete (f := h)).aestronglyMeasurable,
    integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [smul_eq_mul, map_measureReal_apply_of_aemeasurable hX (measurableSet_singleton a), ← hp a]
  rfl

theorem variance_comp_eq_sum {X₀ : Ω → κ} (hX : AEMeasurable X₀ μ) {p : κ → ℝ}
    (hp : ∀ a, μ.real {ω | X₀ ω = a} = p a) (h : κ → ℝ) :
    Var[fun ω => h (X₀ ω); μ] = ∑ a, p a * h a ^ 2 - (∑ a, p a * h a) ^ 2 := by
  have hmem : MemLp (fun ω => h (X₀ ω)) 2 μ := by
    refine MemLp.of_bound
      ((Measurable.of_discrete (f := h)).comp_aemeasurable hX).aestronglyMeasurable
      (∑ a, |h a|) (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs]
    exact Finset.single_le_sum (f := fun a => |h a|) (fun a _ => abs_nonneg _) (mem_univ _)
  rw [variance_eq_sub hmem]
  simp only [Pi.pow_apply]
  rw [integral_comp_eq_sum hX hp (fun a => h a ^ 2), integral_comp_eq_sum hX hp h]

end Discrete

/-! ### Bootstrap laws -/

section Bootstrap

-- Equal laws give equal convergence in distribution.
theorem tendstoInDistribution_of_map_eq {Ω₁ Ω₂ Ω' E : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] [MeasurableSpace Ω'] [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {ν₁ : Measure Ω₁} {ν₂ : Measure Ω₂} [IsProbabilityMeasure ν₁]
    [IsProbabilityMeasure ν₂] {μ' : Measure Ω'} [IsProbabilityMeasure μ'] {S : ℕ → Ω₁ → E}
    {T : ℕ → Ω₂ → E} {Z : Ω' → E} (h : TendstoInDistribution S atTop Z (fun _ => ν₁) μ')
    (hT : ∀ n, AEMeasurable (T n) ν₂) (heq : ∀ n, ν₂.map (T n) = ν₁.map (S n)) :
    TendstoInDistribution T atTop Z (fun _ => ν₂) μ' where
  forall_aemeasurable := hT
  aemeasurable_limit := h.aemeasurable_limit
  tendsto := h.tendsto.congr fun n => Subtype.ext (heq n).symm

-- Transforming every resampled value transforms the bootstrap coupling of the data.
theorem map_bootstrapMeasure {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (x : ℕ → α)
    {f : α → β} (hf : Measurable f) :
    (bootstrapMeasure x).map (fun ω n k => f (ω n k)) = bootstrapMeasure fun k => f (x k) := by
  unfold bootstrapMeasure
  rw [Measure.infinitePi_map_pi
    (μ := fun n => Measure.infinitePi fun _ : ℕ => empiricalLaw x (max n 1))
    (f := fun _ (row : ℕ → α) k => f (row k)) (fun _ => by fun_prop)]
  congr 1
  funext n
  rw [Measure.infinitePi_map_pi (fun _ : ℕ => empiricalLaw x (max n 1)) (f := fun _ => f)
    (fun _ => hf)]
  congr 1
  funext k
  rw [empiricalLaw, empiricalLaw, Measure.map_map hf measurable_from_nat]
  rfl

end Bootstrap

/-! ### Asymptotics of the plug-in estimator -/

section Asymptotics

variable {ι 𝒳 : Type*} [Fintype ι] [DecidableEq ι] [Fintype 𝒳] [DecidableEq 𝒳]
  [MeasurableSpace 𝒳] [MeasurableSingletonClass 𝒳]
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **Asymptotics of the plug-in exchangeable weight.** Let `ι` and `𝒳` be finite, `P` a
probability distribution on the words `ι → 𝒳` with exchangeable weight `λ = λ_ℰ(P)`, and
`X 0, X 1, …` independent random words with law `P`. Let `P̂_n` be the empirical distribution of
`X 0, …, X (n - 1)` and `λ̂_n = λ_ℰ(P̂_n)` the plug-in estimator. Let `Z` be the multinomial
Gaussian limit of `√n (P̂_n - P)`, the centred Gaussian vector in `ℝ^(ι → 𝒳)` with covariance
`C = diag(P) - P Pᵀ`, realised as the identity under `multivariateGaussian 0 C`, and for an orbit
`z` of the words under the permutations of the coordinates let `C_z` be the set of minimizers of
`P` in `z`. Then:
* `√n (λ̂_n - λ)` converges in distribution to `∑_z |z| · min_{x ∈ C_z} Z x`, the sum over the
  orbits;
* if every orbit has a unique minimizer, this limit has the centred normal law of variance
  `∑_z |z|² · min_{x ∈ z} P x - λ²` (the point mass at `0` when the variance is `0`), and the
  bootstrap is consistent: for almost every realisation of the observations, the law of
  `√n (λ̂*_n - λ̂_n)` given them, where `λ̂*_n` is the plug-in estimator of a resample of size `n`
  drawn with replacement from `X 0, …, X (n - 1)` (the law under `bootstrapMeasure`), converges in
  distribution to the same limit.

For `n = 0` the empirical distribution is, by convention, the point mass at the first
observation; the factor `√0 = 0` makes both statistics `0` there.

A. Pearson and M. E. Lladser, *On contamination of symbolic datasets*,
arXiv:2002.05592 (2020), Theorem 4.1, Corollary 4.2 (whose variance
`∑_z |z|² m_z (1 - m_z) - ∑_{z ≠ z'} |z| |z'| m_z m_{z'}`, with `m_z = min_{x ∈ z} P x`, is the one
here) and Corollary 4.5, which states the consistency of the bootstrap as convergence in
probability of the bootstrap distribution function at each point. -/
theorem latentWeight_empiricalDistribution_asymptotics (P : StdSimplex ℝ (ι → 𝒳))
    (X : ℕ → Ω → ι → 𝒳) (hlaw : ∀ x, μ.real {ω | X 0 ω = x} = P.weights x)
    (hindep : iIndepFun X μ) (hident : ∀ n, IdentDistrib (X n) (X 0) μ μ) :
    let ℰ := exchangeableDistributions ι 𝒳
    let C := Matrix.diagonal (fun x => P.weights x) -
      Matrix.vecMulVec (fun x => P.weights x) (fun x => P.weights x)
    let L := fun G : EuclideanSpace ℝ (ι → 𝒳) => ∑ z ∈ (univ : Finset (ι → 𝒳)).image coordOrbit,
      (#z : ℝ) * ⨅ x : z.filter (fun x => P.weights x = ⨅ y : z, P.weights y), G x
    TendstoInDistribution
        (fun (n : ℕ) ω => √(n : ℝ) *
          (latentWeight ℰ (empiricalDistribution (fun k => X k ω) n) - latentWeight ℰ P))
        atTop L (fun _ => μ) (multivariateGaussian 0 C) ∧
      ((∀ z ∈ (univ : Finset (ι → 𝒳)).image coordOrbit,
          #(z.filter fun x => P.weights x = ⨅ y : z, P.weights y) = 1) →
        (multivariateGaussian 0 C).map L = gaussianReal 0
          (∑ z ∈ (univ : Finset (ι → 𝒳)).image coordOrbit, (#z : ℝ) ^ 2 * (⨅ y : z, P.weights y) -
            latentWeight ℰ P ^ 2).toNNReal ∧
        ∀ᵐ ω ∂μ, TendstoInDistribution
          (fun (n : ℕ) ω' => √(n : ℝ) * (latentWeight ℰ (empiricalDistribution (ω' n) n) -
            latentWeight ℰ (empiricalDistribution (fun k => X k ω) n)))
          atTop L (fun _ => bootstrapMeasure fun k => X k ω) (multivariateGaussian 0 C)) := by
  intro ℰ C L
  obtain ⟨hmean, -, hpos, -, -, hclt, -⟩ :=
    multinomial_proportions_clt X (fun x => P.weights x) P.total_of_fintype hlaw hindep hident
  have hL : L = limitFun P := rfl
  have hθ : orbitMinSum (WithLp.toLp 2 fun x => P.weights x) = latentWeight ℰ P :=
    orbitMinSum_eq_latentWeight fun a => by simp
  -- (a): the functional delta method at `P`.
  have hr : Tendsto (fun n : ℕ => √(n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hdelta := hclt.functional_delta_of_continuous hr (hasHadamardDerivWithinAt_orbitMinSum P)
    (fun n => ae_of_all _ fun _ => Set.mem_univ _) (ae_of_all _ fun _ => Set.mem_univ _)
    continuous_orbitMinSum (continuous_limitFun P)
  refine ⟨hdelta.congr (fun n => ae_of_all _ fun ω => ?_) (ae_of_all _ fun G => rfl),
    fun hU => ⟨?_, ?_⟩⟩
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [smul_eq_mul, hθ, orbitMinSum_eq_latentWeight
        fun a => (weights_empiricalDistribution_eq_oneHotMean hn.ne' a).symm]
  -- (b): with unique minimizers the limit is a projection of the Gaussian vector.
  · have hfun : L = fun G => inner ℝ (limitCoeff P) G := funext (limitFun_eq_inner hU)
    have hsum1 := sum_weights_mul_limitCoeff hU (g := id) rfl
    simp only [id] at hsum1
    have hsum2 := sum_weights_mul_limitCoeff hU (g := fun r => r ^ 2) (by simp)
    rw [hfun, map_inner_multivariateGaussian hpos, dotProduct_diagonal_sub_vecMulVec_mulVec, hsum2,
      hsum1, (latentWeight_exchangeableDistributions P).2.1]
    simp_rw [mul_comm (⨅ y : _, _)]
  -- (c): the bootstrap of a statistic that is linear near `P`.
  · set e : (ι → 𝒳) → EuclideanSpace ℝ (ι → 𝒳) := fun a => EuclideanSpace.basisFun (ι → 𝒳) ℝ a
      with he
    have he_meas : Measurable e := Measurable.of_discrete
    set X' : ℕ → Ω → EuclideanSpace ℝ (ι → 𝒳) := fun k ω => e (X k ω) with hX'
    have hint : MemLp (X' 0) 2 μ :=
      MemLp.of_bound (he_meas.comp_aemeasurable (hident 0).aemeasurable_fst).aestronglyMeasurable 1
        (ae_of_all _ fun ω => (OrthonormalBasis.norm_eq_one _ _).le)
    have hpair : Pairwise fun i j => X' i ⟂ᵢ[μ] X' j := fun i j hij =>
      (hindep.comp (fun _ => e) fun _ => he_meas).indepFun hij
    have hidentX : ∀ i, IdentDistrib (X' i) (X' 0) μ μ := fun i => (hident i).comp he_meas
    have hZlaw : ∀ t, HasLaw (fun G => inner ℝ (id G) t)
        (gaussianReal 0 (Var[fun ω => inner ℝ (X' 0 ω) t; μ]).toNNReal)
        (multivariateGaussian 0 C) := by
      intro t
      refine ⟨by fun_prop, ?_⟩
      have h1 : (fun G : EuclideanSpace ℝ (ι → 𝒳) => inner ℝ (id G) t) =
          fun G => inner ℝ t G := funext fun G => real_inner_comm _ _
      have h2 : (fun ω => inner ℝ (X' 0 ω) t) = fun ω => t (X 0 ω) := funext fun ω => by
        simp [X', e, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]
      rw [h1, map_inner_multivariateGaussian hpos t, dotProduct_diagonal_sub_vecMulVec_mulVec, h2,
        variance_comp_eq_sum (hident 0).aemeasurable_fst hlaw]
    have hstrict : HasStrictFDerivAt orbitMinSum (innerSL ℝ (limitCoeff P)) (∫ ω, X' 0 ω ∂μ) := by
      rw [show (∫ ω, X' 0 ω ∂μ) = WithLp.toLp 2 fun x => P.weights x from hmean]
      refine (innerSL ℝ (limitCoeff P)).hasStrictFDerivAt.congr_of_eventuallyEq ?_
      obtain ⟨δ, hδ0, hδ⟩ := exists_gap fun x => P.weights x
      filter_upwards [Metric.ball_mem_nhds (WithLp.toLp 2 fun x => P.weights x) hδ0] with v hv
      have hu : ∀ x, |(v - WithLp.toLp 2 fun x => P.weights x) x| < δ := fun x =>
        lt_of_le_of_lt
          (by simpa using PiLp.norm_apply_le (v - WithLp.toLp 2 fun x => P.weights x) x)
          (by rwa [← dist_eq_norm])
      have key := orbitMinSum_add_sub hδ hu
      rw [add_sub_cancel] at key
      have hθc : orbitMinSum (WithLp.toLp 2 fun x => P.weights x) =
          inner ℝ (limitCoeff P) (WithLp.toLp 2 fun x => P.weights x) := by
        rw [hθ, PiLp.inner_apply, (latentWeight_exchangeableDistributions P).2.1]
        have := sum_weights_mul_limitCoeff hU (g := id) rfl
        simp only [id] at this
        rw [show (∑ a, inner ℝ ((limitCoeff P) a) ((WithLp.toLp 2 fun x => P.weights x) a)) =
          ∑ a, P.weights a * limitCoeff P a from Finset.sum_congr rfl fun a _ => by
            simp [mul_comm], this]
        exact Finset.sum_congr rfl fun z _ => mul_comm _ _
      rw [limitFun_eq_inner hU, inner_sub_right] at key
      rw [innerSL_apply_apply]
      linarith
    have hboot := Bootstrap.ae_tendstoInDistribution_bootstrapVec_of_hasStrictFDerivAt X' hint
      hpair hidentX aemeasurable_id hZlaw hstrict continuous_orbitMinSum.measurable
    filter_upwards [hboot] with ω hω
    -- The bootstrap world of the one-hot data and the resampling of the data have the same
    -- laws of the statistic at every sample size.
    let S : ℕ → (ℕ → ℕ → EuclideanSpace ℝ (ι → 𝒳)) → ℝ := fun n ω'' => √(n : ℝ) •
      (orbitMinSum (Bootstrap.bootMeanVec n ω'') -
        orbitMinSum (Bootstrap.sampleMeanVec (fun i => X' i ω) n))
    have hS : ∀ n, Measurable (S n) := fun n =>
      ((continuous_orbitMinSum.measurable.comp (Bootstrap.measurable_bootMeanVec n)).sub_const
        (orbitMinSum (Bootstrap.sampleMeanVec (fun i => X' i ω) n))).const_smul (√(n : ℝ))
    have hω' : TendstoInDistribution S atTop L (fun _ => Bootstrap.world fun i => X' i ω)
        (multivariateGaussian 0 C) :=
      hω.congr (fun n => ae_of_all _ fun _ => rfl)
        (ae_of_all _ fun G => by rw [hL, limitFun_eq_inner hU]; rfl)
    let Φ : (ℕ → ℕ → ι → 𝒳) → (ℕ → ℕ → EuclideanSpace ℝ (ι → 𝒳)) := fun ω' n k => e (ω' n k)
    have hΦ : Measurable Φ := Measurable.of_eval fun n => Measurable.of_eval fun k =>
      he_meas.comp ((measurable_pi_apply k).comp (measurable_pi_apply n))
    let R : (ℕ → ℕ → EuclideanSpace ℝ (ι → 𝒳)) → (ℕ → ℕ → EuclideanSpace ℝ (ι → 𝒳)) :=
      fun ω'' n k => if n = 0 then X' 0 ω else ω'' n k
    have hR : Measurable R := Measurable.of_eval fun n => Measurable.of_eval fun k => by
      by_cases hn : n = 0
      · simp only [R, hn, ite_true]
        exact measurable_const
      · simp only [R, hn, ite_false]
        exact (measurable_pi_apply k).comp (measurable_pi_apply n)
    have hTS : ∀ (n : ℕ) (ω' : ℕ → ℕ → ι → 𝒳),
        √(n : ℝ) * (latentWeight ℰ (empiricalDistribution (ω' n) n) -
          latentWeight ℰ (empiricalDistribution (fun k => X k ω) n)) = S n (Φ ω') := by
      intro n ω'
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [S]
      · have h1 : orbitMinSum (Bootstrap.bootMeanVec n (Φ ω')) =
            latentWeight ℰ (empiricalDistribution (ω' n) n) :=
          orbitMinSum_eq_latentWeight fun a => by
            rw [weights_empiricalDistribution_eq_oneHotMean hn.ne']
            rfl
        have h2 : orbitMinSum (Bootstrap.sampleMeanVec (fun i => X' i ω) n) =
            latentWeight ℰ (empiricalDistribution (fun k => X k ω) n) :=
          orbitMinSum_eq_latentWeight fun a => by
            rw [weights_empiricalDistribution_eq_oneHotMean hn.ne']
            rfl
        simp only [S, smul_eq_mul, h1, h2]
    have hSR : ∀ n, S n ∘ R = S n := by
      intro n
      funext ω''
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [S]
      · simp [S, R, Bootstrap.bootMeanVec, hn.ne']
    refine tendstoInDistribution_of_map_eq hω' (fun n => ?_) (fun n => ?_)
    · exact ((hS n).comp hΦ).aemeasurable.congr (ae_of_all _ fun ω' => (hTS n ω').symm)
    · calc (bootstrapMeasure fun k => X k ω).map (fun ω' => √(n : ℝ) *
              (latentWeight ℰ (empiricalDistribution (ω' n) n) -
                latentWeight ℰ (empiricalDistribution (fun k => X k ω) n)))
            = (bootstrapMeasure fun k => X k ω).map (S n ∘ Φ) := by
              congr 1
              funext ω'
              exact hTS n ω'
        _ = ((bootstrapMeasure fun k => X k ω).map Φ).map (S n) := (Measure.map_map (hS n) hΦ).symm
        _ = (bootstrapMeasure fun i => X' i ω).map (S n) := by
              rw [map_bootstrapMeasure (fun k => X k ω) he_meas]
        _ = ((Bootstrap.world fun i => X' i ω).map R).map (S n) := by
              rw [← Bootstrap.map_world_bootstrapMeasure]
        _ = (Bootstrap.world fun i => X' i ω).map (S n ∘ R) := Measure.map_map (hS n) hR
        _ = (Bootstrap.world fun i => X' i ω).map (S n) := by rw [hSR n]

end Asymptotics

end MathlibExt.Probability.Statistics.LatentWeight
