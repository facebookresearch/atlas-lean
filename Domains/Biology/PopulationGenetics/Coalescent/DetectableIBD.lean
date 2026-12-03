/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Coalescent.MutationPairwise
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
public import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.Distributions.TwoValued

/-!
# Detectable pair indicators on one marked Kingman tree

The random inputs are a single ranked genealogy with its holding times, and two independent
unit exponential clocks per branch. On a branch of length `t` in generations, dividing a clock
by `t` gives the distance to the first point of a rate-`t` Poisson process. Distinct pairs read
the **same** clock on every branch their paths share. No independence of pairs is imposed.

Source: S. D. Temple and E. A. Thompson, *Identity-by-descent segments in large samples*,
Theoretical Population Biology (2025), §§2–4, <https://doi.org/10.1016/j.tpb.2025.06.003>.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Finset
open MathlibExt.Biology.PopulationGenetics.Coalescent

namespace Domains.Biology.PopulationGenetics.Coalescent.DetectableIBD

/-- The clocks indexed by side and branch are used for every pair in a given realization. -/
abbrev Outcome (n : ℕ) := ((Icc 2 n → ℝ) × RankedHistory n) × (Bool × KingmanBranch n → ℝ)

/-- Product of the Kingman genealogy law and the independent unit exponential branch clocks. -/
def law (n : ℕ) : Measure (Outcome n) :=
  (kingmanGenealogyMeasure n).prod (Measure.pi fun _ : Bool × KingmanBranch n => expMeasure 1)

instance (n : ℕ) : IsProbabilityMeasure (law n) := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  unfold law
  infer_instance

/-- Direction used to test a pair: the right side alone, or the entire segment around the locus. -/
inductive Extent where
  | right
  | spanning
  deriving DecidableEq

/-- Threshold a right length `r` or the sum of the two lengths `l+r`; equality counts. -/
def Extent.detects (e : Extent) (w l r : ENNReal) : Prop :=
  match e with
  | .right => w ≤ r
  | .spanning => w ≤ l + r

/-- First crossover distance on one side of a path. Each branch clock is divided by the
branch length in generations; a zero-length branch imposes no restriction. An empty path
has infinite extent. `false` denotes the left side and `true` the right. -/
def reach {n : ℕ} (N : ℝ) (s : LineagePair n) (side : Bool) (ω : Outcome n) : ENNReal :=
  ⨅ b : KingmanBranch n,
    let t := N * (kingmanBranchLength n ω.1.1 b : ℝ)
    if b ∈ pairPath ω.1.2 s.1 ∧ 0 < t then ENNReal.ofReal (ω.2 (side, b) / t) else ⊤

/-- The zero-one random variable of threshold detection for an unordered pair. -/
def hit {n : ℕ} (e : Extent) (N w : ℝ) (s : LineagePair n) (ω : Outcome n) : ℝ := by
  classical
  exact if e.detects (ENNReal.ofReal w) (reach N s false ω) (reach N s true ω) then 1 else 0

/-- The shared-tree path minimum is measurable: the history is discrete and there are finitely
many branches. -/
@[fun_prop] theorem measurable_reach {n : ℕ} (N : ℝ) (s : LineagePair n) (side : Bool) :
    Measurable (reach N s side) := by
  apply Measurable.iInf
  intro b
  have ht : Measurable fun ω : Outcome n => N * (kingmanBranchLength n ω.1.1 b : ℝ) := by
    unfold kingmanBranchLength
    fun_prop
  have hb : MeasurableSet {ω : Outcome n | b ∈ pairPath ω.1.2 s.1} :=
    (measurable_snd.comp measurable_fst) (MeasurableSet.of_discrete :
      MeasurableSet {h : RankedHistory n | b ∈ pairPath h s.1})
  apply Measurable.ite (hb.inter (measurableSet_lt measurable_const ht)) _ measurable_const
  exact ENNReal.measurable_ofReal.comp (((measurable_pi_apply _).comp measurable_snd).div ht)

@[fun_prop] theorem measurable_hit {n : ℕ} (e : Extent) (N w : ℝ) (s : LineagePair n) :
    Measurable (hit e N w s) := by
  classical
  apply Measurable.ite _ measurable_const measurable_const
  cases e <;> apply measurableSet_le measurable_const <;> fun_prop

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]

/-- The empirical rate: count the detected pairs and divide by the number of pairs. -/
def rate (X : ι → Ω → ℝ) (ω : Ω) : ℝ := (∑ i, X i ω) / Fintype.card ι

/-- Center each indicator by its own expectation under the joint law. -/
def centered (μ : Measure Ω) (X : ι → Ω → ℝ) (i : ι) (ω : Ω) : ℝ :=
  X i ω - ∫ u, X i u ∂μ

/-- The normalizer squared: sum of *individual* variances, not variance of the sum. -/
def omega (μ : Measure Ω) (X : ι → Ω → ℝ) : ℝ := ∑ i, variance (X i) μ

/-- Centered count divided by the square root of the marginal variance sum (Eqs. 2–3). -/
def standardized (μ : Measure Ω) (X : ι → Ω → ℝ) (ω : Ω) : ℝ :=
  (∑ i, centered μ X i ω) / Real.sqrt (omega μ X)

/-- Conditional sign hypothesis of Theorems 3.1 and 3.3. The sigma algebra is generated by
one real variable: the sum of all *other* centered indicators, not the full vector of others. -/
def ConditionalSign (μ : Measure Ω) (X : ι → Ω → ℝ) : Prop :=
  ∀ i, let rest := fun ω => (∑ j, centered μ X j ω) - centered μ X i ω
       ∀ᵐ ω ∂μ, 0 ≤ (μ[fun u => centered μ X i u * rest u |
         MeasurableSpace.comap rest (borel ℝ)]) ω

/-- Lift a pair from sample `i` to its two labels in a pooled tree of `ℓ*n` leaves. The
consecutive blocks are disjoint; their indicators are nevertheless evaluated on one outcome. -/
def blockPair {ℓ n : ℕ} (i : Fin ℓ) (s : LineagePair n) : LineagePair (ℓ * n) :=
  let emb : Fin n ↪ Fin (ℓ * n) :=
    (⟨fun a => (i, a), fun _ _ h => congrArg Prod.snd h⟩ : Fin n ↪ Fin ℓ × Fin n).trans
      finProdFinEquiv.toEmbedding
  ⟨s.1.map emb, by simpa only [card_map] using s.2⟩

/-- Along an arbitrary sequence of rows, the sample size and scaled population diverge,
while `Nw/n²` and `n/(Nw)` both tend to zero (Theorem 3.1). -/
structure Regime (n : ℕ → ℕ) (N w : ℕ → ℝ) : Prop where
  population_pos : ∀ k, 0 < N k
  threshold_pos : ∀ k, 0 < w k
  sample_increases : Filter.Tendsto n Filter.atTop Filter.atTop
  scaled_increases : Filter.Tendsto (fun k => N k * w k) Filter.atTop Filter.atTop
  many_pairs : Filter.Tendsto (fun k => N k * w k / (n k : ℝ) ^ 2) Filter.atTop (nhds 0)
  sparse_sample : Filter.Tendsto (fun k => (n k : ℝ) / (N k * w k)) Filter.atTop (nhds 0)

/-- A pair event has probability equal to the integral of its indicator. -/
theorem integral_hit_eq_prob {n : ℕ} (e : Extent) (N w : ℝ) (s : LineagePair n) :
    (∫ ω, hit e N w s ω ∂law n) = (law n).real {ω | hit e N w s ω = 1} := by
  apply integral_of_ae_eq_zero_or_one (measurable_hit ..).aemeasurable
  exact Filter.Eventually.of_forall fun ω => by unfold hit; split <;> simp

/-- For identically distributed zero-one indicators it suffices that their means agree:
`Ω = choose(n,2) p (1-p)`. No independence hypothesis enters this identity. -/
theorem omega_hits {n : ℕ} (e : Extent) (N w p : ℝ)
    (hp : ∀ s : LineagePair n, (∫ ω, hit e N w s ω ∂law n) = p) :
    omega (law n) (hit e N w) = (n.choose 2 : ℝ) * p * (1 - p) := by
  have hv (s : LineagePair n) : variance (hit e N w s) (law n) = p * (1 - p) := by
    have hm := (measurable_hit e N w s).aestronglyMeasurable (μ := law n)
    have h2 : MemLp (hit e N w s) 2 (law n) := .of_bound hm 1
      (Filter.Eventually.of_forall fun ω => by unfold hit; split <;> simp)
    have he : (hit e N w s) ^ 2 = hit e N w s := by
      funext ω
      simp only [Pi.pow_apply, hit]; split <;> norm_num
    rw [variance_eq_sub h2, he, hp]
    ring
  simp only [omega, hv, sum_const, card_univ, card_lineagePair, nsmul_eq_mul]
  ring

/-- The exact variance of the count consists of `Ω` and the ordered off-diagonal covariances.
There is no assumption that these covariances vanish. -/
theorem variance_count [DecidableEq ι] (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ι → Ω → ℝ)
    (hX : ∀ i, MemLp (X i) 2 μ) :
    variance (fun ω => ∑ i, X i ω) μ = omega μ X +
      ∑ i, ∑ j ∈ univ.erase i, covariance (X i) (X j) μ := by
  rw [variance_fun_sum hX, omega, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← covariance_self (hX i).aemeasurable, add_comm]
  exact (sum_erase_add _ _ (mem_univ i)).symm

/-- Substituting `Nw = c*x^a` into both scaling ratios (Eqs. 10–11). -/
theorem power_ratios {x c : ℝ} (hx : 0 < x) (a : ℝ) :
    c * x ^ a / x ^ 2 = c * x ^ (a - 2) ∧
      x / (c * x ^ a) = c⁻¹ * x ^ (1 - a) := by
  simp only [Real.rpow_sub hx, Real.rpow_two, Real.rpow_one]
  constructor <;> ring_nf

/-- Balancing the two decay exponents maximizes the slower decay exponent at `1/2`.
This is about the two hypotheses, not a distance between distributions. -/
theorem balance_exponents (a : ℝ) :
    min (2 - a) (a - 1) ≤ 1 / 2 ∧ (min (2 - a) (a - 1) = 1 / 2 ↔ a = 3 / 2) := by
  rcases le_total (2 - a) (a - 1) with h | h
  · rw [min_eq_left h]
    exact ⟨by linarith, ⟨fun ha => by linarith, fun ha => by linarith⟩⟩
  · rw [min_eq_right h]
    exact ⟨by linarith, ⟨fun ha => by linarith, fun ha => by linarith⟩⟩

/-- Failure on a single separating branch rules out right-sided detection. The same clock
therefore rules out every other pair whose path contains this branch. -/
theorem hit_right_eq_zero_of_branch {n : ℕ} {N w : ℝ} {s : LineagePair n} {ω : Outcome n}
    {b : KingmanBranch n} (hb : b ∈ pairPath ω.1.2 s.1)
    (ht : 0 < N * (kingmanBranchLength n ω.1.1 b : ℝ))
    (hshort : ENNReal.ofReal (ω.2 (true, b) / (N * (kingmanBranchLength n ω.1.1 b : ℝ))) <
      ENNReal.ofReal w) : hit .right N w s ω = 0 := by
  have h : reach N s true ω ≤ ENNReal.ofReal (ω.2 (true, b) /
      (N * (kingmanBranchLength n ω.1.1 b : ℝ))) := by
    unfold reach
    exact (iInf_le _ b).trans (by simp [hb, ht])
  simp [hit, Extent.detects, not_le.mpr (h.trans_lt hshort)]

/-- For `1 < a < 2`, both power terms in the scaling ratios tend to zero. -/
theorem power_ratios_tendsto {a c : ℝ} (h₁ : 1 < a) (h₂ : a < 2) :
    Filter.Tendsto (fun x : ℝ => c * x ^ (a - 2)) Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun x : ℝ => c⁻¹ * x ^ (1 - a)) Filter.atTop (nhds 0) := by
  constructor
  · simpa [neg_sub, mul_zero] using
      (tendsto_rpow_neg_atTop (sub_pos.mpr h₂)).const_mul c
  · simpa [neg_sub, mul_zero] using
      (tendsto_rpow_neg_atTop (sub_pos.mpr h₁)).const_mul c⁻¹

/-- Integrating the no-crossover survival over the two-leaf exponential clock gives
`1 / (1 + 2Nw)` (Eq. 5). Here `x = Nw`. -/
theorem integral_pair_survival {x : ℝ} (hx : 0 ≤ x) :
    (∫ t, Real.exp (-(2 * x * t)) ∂expMeasure 1) = (1 + 2 * x)⁻¹ := by
  rw [integral_expMeasure_eq_setIntegral zero_lt_one]
  simp only [one_mul, ← Real.exp_add]
  have he (t : ℝ) : -t + -(2 * x * t) = -(1 + 2 * x) * t := by ring
  simp_rw [he]
  rw [integral_exp_mul_Ioi (by linarith : -(1 + 2 * x) < 0)]
  simp only [mul_zero, Real.exp_zero, neg_div_neg_eq, one_div]

/-- An affine contrast of the limiting independent standard normals has mean `d` and variance
`∑ i, a i ^ 2`, including the degenerate case of all weights zero. -/
theorem hasLaw_affine_normal {ℓ : ℕ} (a : Fin ℓ → ℝ) (d : ℝ) :
    HasLaw (fun z : Fin ℓ → ℝ => d + ∑ i, a i * z i)
      (gaussianReal d (∑ i, NNReal.mk (a i ^ 2) (sq_nonneg _)))
      (Measure.pi fun _ => gaussianReal 0 1) := by
  let P := Measure.pi fun _ : Fin ℓ => gaussianReal 0 1
  let X := fun (i : Fin ℓ) (z : Fin ℓ → ℝ) => a i * z i
  have hX (i) : HasLaw (X i) (gaussianReal 0 (NNReal.mk (a i ^ 2) (sq_nonneg _))) P := by
    simpa [P, X] using gaussianReal_const_mul
      (measurePreserving_eval (fun _ : Fin ℓ => gaussianReal 0 1) i).hasLaw (a i)
  have hind : iIndepFun X P := iIndepFun_pi (X := fun i x => a i * x) (fun i => by fun_prop)
  have hg := hind.hasGaussianLaw_fun_sum fun i => (hX i).hasGaussianLaw
  have hm : (∫ z, ∑ i, X i z ∂P) = 0 := by
    rw [integral_finsetSum _ fun i _ => (hX i).hasGaussianLaw.integrable]
    simp only [fun i => (hX i).integral_eq, integral_id_gaussianReal, Finset.sum_const_zero]
  have hv : variance (fun z => ∑ i, X i z) P = ∑ i, a i ^ 2 := by
    rw [show (fun z => ∑ i, X i z) = ∑ i, X i from by ext; simp]
    rw [IndepFun.variance_sum (fun i _ => (hX i).hasGaussianLaw.memLp_two)
      (fun _ _ _ _ hij => hind.indepFun hij)]
    refine sum_congr rfl fun i _ => ?_
    rw [← variance_id_map (hX i).aemeasurable, (hX i).map_eq, variance_id_gaussianReal,
      NNReal.coe_mk]
  have hsum : HasLaw (fun z => ∑ i, X i z)
      (gaussianReal 0 (∑ i, NNReal.mk (a i ^ 2) (sq_nonneg _))) P := by
    refine ⟨hg.aemeasurable, ?_⟩
    rw [hg.map_eq_gaussianReal, hm, hv]
    congr 1
    apply NNReal.eq
    rw [Real.coe_toNNReal _ (Finset.sum_nonneg fun i _ => sq_nonneg (a i)), NNReal.coe_sum]
    rfl
  simpa [X] using gaussianReal_const_add hsum d

/-- Continuous mapping form of the affine-contrast corollary. Applied to the joint limit of
Theorem 4.3, the limiting statistic is `d + ∑ i, a i * z i` on the product normal space;
`hasLaw_affine_normal` identifies its exact (possibly degenerate) scalar Gaussian law. -/
theorem tendsto_affine_of_joint {ℓ : ℕ} {S : ℕ → Type*} [∀ k, MeasurableSpace (S k)]
    {P : (k : ℕ) → Measure (S k)} [∀ k, IsProbabilityMeasure (P k)]
    {V : (k : ℕ) → S k → Fin ℓ → ℝ} (a : Fin ℓ → ℝ) (d : ℝ)
    (h : TendstoInDistribution V Filter.atTop id P (Measure.pi fun _ => gaussianReal 0 1)) :
    TendstoInDistribution (fun k u => d + ∑ i, a i * V k u i) Filter.atTop
      (fun z => d + ∑ i, a i * z i) P (Measure.pi fun _ => gaussianReal 0 1) :=
  h.continuous_comp (g := fun z : Fin ℓ → ℝ => d + ∑ i, a i * z i) (by fun_prop)

end Domains.Biology.PopulationGenetics.Coalescent.DetectableIBD
