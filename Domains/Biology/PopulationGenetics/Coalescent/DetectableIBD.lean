/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Coalescent.MutationPairwise
public import Mathlib.Algebra.BigOperators.Expect
public import MathlibExt.Probability.FiniteFamilySums
import Mathlib.Probability.Distributions.TwoValued

/-!
# Detectable pair indicators on one marked Kingman tree

The random inputs are a single ranked genealogy with its holding times, and two independent
unit exponential clocks per branch. On a branch of length `t` in generations, dividing a clock
by `t` gives the distance to the first point of a rate-`t` Poisson process. Distinct pairs read
the **same** clock on every branch their paths share. No independence of pairs is imposed.

Temple and Thompson sample haploid gene copies. Their `N` is the gene-copy population size
(`M = 2D` for `D` diploid individuals), not the diploid individual count. A Kingman time unit
is `N` generations. With one crossover per Morgan per meiosis, `w` is a distance in Morgans.

Source: S. D. Temple and E. A. Thompson, *Identity-by-descent segments in large samples*,
Theoretical Population Biology (2025), §§2–4, <https://doi.org/10.1016/j.tpb.2025.06.003>.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators
open ProbabilityTheory.FiniteFamily
open MathlibExt.Biology.PopulationGenetics.Coalescent

namespace Domains.Biology.PopulationGenetics.Coalescent.DetectableIBD

/-- The clocks indexed by side and branch are used for every pair in a given realization. -/
abbrev Outcome (n : ℕ) := ((Icc 2 n → ℝ) × RankedHistory n) × (Bool × KingmanBranch n → ℝ)

/-- Law of the genealogy of `n` sampled haploid copies and its unit exponential crossover clocks.
The clocks are independent of the tree, not resampled for each pair. In Temple–Thompson §§2.1–2.2
one tree time unit is `N` generations for `N` haploid gene copies (`2D` for `D` diploid
individuals); rescaling these clocks gives distances in Morgans at unit rate per meiosis. -/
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

/-- First crossover distance in Morgans on one side of a haploid pair path (Temple–Thompson
§2.2). The source’s `N` counts gene copies, hence is `2D` for `D` diploid individuals. One
coalescent time unit is `N` generations. Each unit exponential clock is divided by the branch
length in generations (one crossover per Morgan per meiosis); a zero-length branch imposes no
restriction. An empty path has infinite extent. The side is `false` for left, `true` for right. -/
def reach {n : ℕ} (N : ℝ) (s : LineagePair n) (side : Bool) (ω : Outcome n) : ENNReal :=
  ⨅ b : KingmanBranch n,
    let t := N * (kingmanBranchLength n ω.1.1 b : ℝ)
    if b ∈ pairPath ω.1.2 s.1 ∧ 0 < t then ENNReal.ofReal (ω.2 (side, b) / t) else ⊤

/-- Detection indicator for two haploid copies at threshold `w` Morgans. With `N` gene copies
(`2D` for `D` diploid individuals), one time unit equals `N` generations. Temple–Thompson §2.3
tests right reach alone or the sum of the left and right reaches on the same marked path. -/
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

/-- A labeled pair carried into a larger genealogy by an injective relabeling. -/
def liftPair {n m : ℕ} (f : Fin n ↪ Fin m) (s : LineagePair n) : LineagePair m :=
  ⟨s.val.map f, (card_map _).trans s.property⟩

/-- Label of a haploid copy in sample block `i` of a pooled genealogy. The images of distinct
blocks are disjoint; block `i` uses labels `n*i` through `n*(i+1)-1`. -/
def blockEmbedding {ℓ n : ℕ} (i : Fin ℓ) : Fin n ↪ Fin (ℓ * n) :=
  (⟨fun a => (i, a), fun _ _ h => congrArg Prod.snd h⟩ : Fin n ↪ Fin ℓ × Fin n).trans
    finProdFinEquiv.toEmbedding

/-- A pair in block `i` lifted to the single common genealogy of all `ℓ*n` haploid copies. -/
def blockPair {ℓ n : ℕ} (i : Fin ℓ) (s : LineagePair n) : LineagePair (ℓ * n) :=
  liftPair (blockEmbedding i) s

/-- Empirical detectable rate (Temple–Thompson Eq. (1)): the arithmetic average over
unordered pairs of sampled haploid copies at threshold `w` Morgans. `N` is the gene-copy
population size, or twice the number of diploid individuals. -/
def detectableRate {n : ℕ} (e : Extent) (N w : ℝ) (ω : Outcome n) : ℝ :=
  𝔼 s : LineagePair n, hit e N w s ω

/-- Along an arbitrary sequence of rows, the sample size and scaled population diverge,
while `Nw/n²` and `n/(Nw)` both tend to zero (Temple–Thompson Theorem 3.1). Here `n` counts
sampled haploid copies, `N` counts population gene copies (`2D` for `D` diploid individuals),
one coalescent unit is `N` generations, and `w` is a distance in Morgans. This is a scaling
condition only; it does not assert a conditional sign. -/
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
    sumVariance (law n) (hit e N w) = (n.choose 2 : ℝ) * p * (1 - p) := by
  have hv (s : LineagePair n) : variance (hit e N w s) (law n) = p * (1 - p) := by
    have hm := (measurable_hit e N w s).aestronglyMeasurable (μ := law n)
    have h2 : MemLp (hit e N w s) 2 (law n) := .of_bound hm 1
      (Filter.Eventually.of_forall fun ω => by unfold hit; split <;> simp)
    have he : (hit e N w s) ^ 2 = hit e N w s := by
      funext ω
      simp only [Pi.pow_apply, hit]; split <;> norm_num
    rw [variance_eq_sub h2, he, hp]
    ring
  simp only [sumVariance, hv, sum_const, card_univ, card_lineagePair, nsmul_eq_mul]
  ring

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

end Domains.Biology.PopulationGenetics.Coalescent.DetectableIBD
