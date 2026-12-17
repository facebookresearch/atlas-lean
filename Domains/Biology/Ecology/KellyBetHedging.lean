/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import MathlibExt.GameTheory.StrategicGame
public import MathlibExt.Probability.Statistics.ExactTests.MultinomialTotals
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.StrongLaw
import MathlibExt.Probability.Distributions.Uniform

/-!
# Kelly bet-hedging as the unique competitive equilibrium

A lineage meets i.i.d. environments `X₁, X₂, …` and randomizes the phenotypes of its offspring
with a distribution `f`; phenotype `j` has fitness `o i j` in environment `i`. Its size after `n`
generations is `W_n(f) = ∏_{t < n} ō_{X_t}(f)`, with `ō_i(f) = ∑ j, o i j * f j`, and
`W_n(f) ^ (1 / n)` tends almost surely to the growth rate `G(f) = ∏ i, ō_i(f) ^ p i`. A Kelly
strategy maximizes `G`; with two environments it is given by the Kelly fraction. Two lineages
with strategies `f` and `g`, meeting the same environments, compete with fairly randomized initial
sizes `W₀` and `V₀`, independent and uniform on `[0, L]`: the payoff of `f` against `g` is
`M_n(f, g) = P(V₀ W_n(g) < W₀ W_n(f))`. At every horizon `n ≥ 1` the Kelly fraction is the
unique Nash equilibrium, and a strict one; it remains so for independent environments that are
not identically distributed, with the Kelly fraction of the mean environment probability over the
horizon.

## Main definitions

* `lineageSize`, `growthRate`: the lineage size `W_n(f)` and the growth rate `G(f)`.
* `kellyFraction`: the Kelly fraction of the two-environment model.
* `competitivePayoff`, `competitiveGame`: the payoff `M_n(f, g)` and the game it defines.

## Main statement

* `kelly_bet_hedging_unique_competitive_equilibrium`.

## Implementation notes

The proof is the competitive optimality argument of Bell and Cover: the Kuhn–Tucker conditions of
the Kelly fraction give `E[W_n(f) / W_n(f*)] ≤ 1`, and a uniform initial size on `[0, L]` gives
`P(r W₀ > V₀) ≤ r / 2`, strictly for `r > 1`, so that `M_n(f, f*) ≤ 1 / 2`. The uniform law must
start at `0`: on `[1, 2]`, for instance, the bound fails near `r = 1`. At the horizon `n = 0`
every payoff is `1 / 2`.

## References

* O. Tal and T. D. Tran, "Adaptive bet-hedging revisited: considerations of risk and time
  horizon", Bulletin of Mathematical Biology 82 (2020), Article 50.
* R. M. Bell and T. M. Cover, "Competitive optimality of logarithmic investment", Mathematics of
  Operations Research 5 (1980), 161–166.
-/

@[expose] public section

namespace Domains.Biology.Ecology.KellyBetHedging

open MeasureTheory ProbabilityTheory Filter Topology Matrix Convexity
open scoped ENNReal

/-! ### The model -/

section Model

open Finset

variable {k : ℕ}

/-- **Lineage size in the Kelly bet-hedging model.** For a fitness matrix `o`, phenotype `j`
having fitness `o i j` in environment `i`, a phenotype distribution `f` and an environment
sequence `x`, generation `t` meeting environment `x t`, the lineage size after `n` generations is
`W_n(f) = ∏_{t < n} ō_{x t}(f)`: the size of a lineage of initial size `1` whose individuals take
phenotype `j` with probability `f j`. Here `ō_i(f) = ∑ j, o i j * f j`, the entry `i` of
`o *ᵥ f`, is the mean fitness in environment `i`.

Source: O. Tal and T. D. Tran, "Adaptive bet-hedging revisited: considerations of risk and time
horizon", Bulletin of Mathematical Biology 82 (2020), Article 50, Eq. (2). -/
noncomputable def lineageSize (o : Matrix (Fin k) (Fin k) ℝ) (f : Fin k → ℝ) (x : ℕ → Fin k)
    (n : ℕ) : ℝ :=
  ∏ t ∈ range n, (o *ᵥ f) (x t)

/-- **Growth rate in the Kelly bet-hedging model.** For environment probabilities `p` and a
phenotype distribution `f`, the growth rate is the product of real powers
`G(f) = ∏ i, ō_i(f) ^ p i`, where `ō_i(f) = ∑ j, o i j * f j`, the entry `i` of `o *ᵥ f`, is the
mean fitness in environment `i`.

Source: O. Tal and T. D. Tran, "Adaptive bet-hedging revisited: considerations of risk and time
horizon", Bulletin of Mathematical Biology 82 (2020), Article 50, Appendix A. -/
noncomputable def growthRate (o : Matrix (Fin k) (Fin k) ℝ) (p f : Fin k → ℝ) : ℝ :=
  ∏ i, (o *ᵥ f) i ^ p i

-- The lineage size is `∏ i, ō_i(f) ^ H_i`, where `H_i` counts the generations with
-- environment `i`.
theorem lineageSize_eq_prod_pow (o : Matrix (Fin k) (Fin k) ℝ) (f : Fin k → ℝ) (x : ℕ → Fin k)
    (n : ℕ) : lineageSize o f x n = ∏ i, (o *ᵥ f) i ^ #{t ∈ range n | x t = i} := by
  unfold lineageSize
  rw [← Finset.prod_fiberwise (range n) x]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Finset.prod_congr rfl fun t ht => by rw [(Finset.mem_filter.mp ht).2], Finset.prod_const]

private lemma mulVec_nonneg {o : Matrix (Fin k) (Fin k) ℝ} (ho : ∀ i j, 0 ≤ o i j)
    {f : Fin k → ℝ} (hf : ∀ j, 0 ≤ f j) (i : Fin k) : 0 ≤ (o *ᵥ f) i := by
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.sum_nonneg fun j _ => mul_nonneg (ho i j) (hf j)

theorem growthRate_nonneg {o : Matrix (Fin k) (Fin k) ℝ} (ho : ∀ i j, 0 ≤ o i j)
    {p f : Fin k → ℝ} (hf : ∀ j, 0 ≤ f j) : 0 ≤ growthRate o p f :=
  Finset.prod_nonneg fun i _ => Real.rpow_nonneg (mulVec_nonneg ho hf i) _

end Model

/-! ### The growth rate as an almost sure limit -/

section GrowthRate

open Finset

variable {k : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

-- Environment frequencies converge almost surely to the environment probabilities.
private lemma tendsto_freq_ae {X : ℕ → Ω → Fin k} (hX : ∀ t, Measurable (X t))
    (hind : iIndepFun X P) {p : Fin k → ℝ} (hlaw : ∀ t i, P.real {ω | X t ω = i} = p i)
    (i : Fin k) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => (#{t ∈ range n | X t ω = i} : ℝ) / n) atTop (𝓝 (p i)) := by
  set g : Fin k → ℝ := fun e => if e = i then 1 else 0 with hg_def
  have hg : Measurable g := measurable_of_finite g
  have hident : ∀ t, IdentDistrib (X t) (X 0) P P := by
    intro t
    refine ⟨(hX t).aemeasurable, (hX 0).aemeasurable, ?_⟩
    rw [Measure.ext_iff_singleton]
    intro e
    rw [Measure.map_apply (hX t) (measurableSet_singleton e),
      Measure.map_apply (hX 0) (measurableSet_singleton e)]
    have h1 := hlaw t e
    rw [← hlaw 0 e] at h1
    exact (measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _)).mp h1
  have hlim := strong_law_ae_real (fun t => g ∘ X t)
    (Integrable.of_bound ((hg.comp (hX 0)).aestronglyMeasurable) 1
      (Eventually.of_forall fun ω => by
        simp only [Function.comp_apply, hg_def]
        split_ifs <;> simp))
    (fun s t hst => (hind.indepFun hst).comp hg hg)
    (fun t => (hident t).comp hg)
  have hmean : ∫ ω, (g ∘ X 0) ω ∂P = p i := by
    have : (g ∘ X 0) = (X 0 ⁻¹' {i}).indicator 1 := by
      ext ω
      by_cases h : X 0 ω = i <;> simp [hg_def, h]
    rw [this, integral_indicator_one ((hX 0) (measurableSet_singleton i)), ← hlaw 0 i]
    rfl
  filter_upwards [hlim] with ω hω
  rw [hmean] at hω
  refine hω.congr fun n => ?_
  congr 1
  simp only [Function.comp_apply, hg_def]
  rw [Finset.sum_boole]

private lemma ae_forall_ne_of_prob_zero {X : ℕ → Ω → Fin k} {i : Fin k}
    (h0 : ∀ t, P.real {ω | X t ω = i} = 0) : ∀ᵐ ω ∂P, ∀ t, X t ω ≠ i := by
  rw [ae_all_iff]
  intro t
  have h : P {ω | X t ω = i} = 0 := (measureReal_eq_zero_iff (measure_ne_top _ _)).mp (h0 t)
  rw [ae_iff]
  simpa using h

-- For i.i.d. environments, `W_n(f) ^ (1 / n)` converges almost surely to the growth rate
-- `G(f) = ∏ i, ō_i(f) ^ p_i`.
theorem tendsto_lineageSize_rpow_ae {o : Matrix (Fin k) (Fin k) ℝ} (ho : ∀ i j, 0 ≤ o i j)
    {f : Fin k → ℝ} (hf : ∀ j, 0 ≤ f j) {X : ℕ → Ω → Fin k} (hX : ∀ t, Measurable (X t))
    (hind : iIndepFun X P) {p : Fin k → ℝ} (hlaw : ∀ t i, P.real {ω | X t ω = i} = p i) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => lineageSize o f (X · ω) n ^ (1 / (n : ℝ))) atTop
      (𝓝 (growthRate o p f)) := by
  have hfreq : ∀ᵐ ω ∂P, ∀ i, Tendsto (fun n : ℕ => (#{t ∈ range n | X t ω = i} : ℝ) / n)
      atTop (𝓝 (p i)) := ae_all_iff.mpr (tendsto_freq_ae hX hind hlaw)
  have hzero : ∀ᵐ ω ∂P, ∀ i, p i = 0 → ∀ t, X t ω ≠ i := by
    rw [ae_all_iff]
    intro i
    by_cases hpi : p i = 0
    · filter_upwards [ae_forall_ne_of_prob_zero (fun t => (hlaw t i).trans hpi)] with ω hω _
      exact hω
    · exact Eventually.of_forall fun ω h => absurd h hpi
  filter_upwards [hfreq, hzero] with ω hω hω0
  have key : ∀ n : ℕ, lineageSize o f (X · ω) n ^ (1 / (n : ℝ)) =
      ∏ i, (o *ᵥ f) i ^ ((#{t ∈ range n | X t ω = i} : ℝ) / n) := by
    intro n
    rw [lineageSize_eq_prod_pow, ← Real.finsetProd_rpow _ _
      (fun i _ => pow_nonneg (mulVec_nonneg ho hf i) _)]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (mulVec_nonneg ho hf i), mul_one_div]
  simp_rw [key]
  unfold growthRate
  refine tendsto_finsetProd _ fun i _ => ?_
  by_cases h : (o *ᵥ f) i ≠ 0 ∨ p i ≠ 0
  · rcases h with h | h
    · exact (Real.continuousAt_const_rpow h).tendsto.comp (hω i)
    · exact (Real.continuousAt_const_rpow' h).tendsto.comp (hω i)
  · push Not at h
    obtain ⟨h1, h2⟩ := h
    have hc : ∀ n : ℕ, #{t ∈ range n | X t ω = i} = 0 := by
      intro n
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro t _
      exact hω0 i h2 t
    simp only [hc, h1, h2, Nat.cast_zero, zero_div, Real.rpow_zero]
    exact tendsto_const_nhds

end GrowthRate

/-! ### Kelly strategies -/

section Kelly

open Finset

variable {k : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem continuous_growthRate (o : Matrix (Fin k) (Fin k) ℝ) {p : Fin k → ℝ}
    (hp : ∀ i, 0 ≤ p i) : Continuous (growthRate o p) := by
  unfold growthRate
  refine continuous_finsetProd _ fun i _ => ?_
  refine (Real.continuous_rpow_const (hp i)).comp ?_
  simp only [Matrix.mulVec, dotProduct]
  exact continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j)

-- A Kelly strategy, a maximizer of the growth rate over the simplex, exists.
theorem exists_forall_growthRate_le (o : Matrix (Fin k) (Fin k) ℝ) (p : StdSimplex ℝ (Fin k)) :
    ∃ f : StdSimplex ℝ (Fin k), ∀ g : StdSimplex ℝ (Fin k),
      growthRate o p.weights g.weights ≤ growthRate o p.weights f.weights := by
  have hc : Continuous fun g : StdSimplex ℝ (Fin k) => growthRate o p.weights g.weights :=
    (continuous_growthRate o (fun i => p.weights_nonneg i)).comp
      (continuous_pi fun j => StdSimplex.continuous_weights_apply ℝ j)
  have : Nonempty (StdSimplex ℝ (Fin k)) := ⟨p⟩
  obtain ⟨f, -, hf⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hc.continuousOn
  exact ⟨f, fun g => hf (Set.mem_univ g)⟩

private lemma integral_comp_eq_sum {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {Y : Ω → α} (hY : Measurable Y) (h : α → ℝ) :
    ∫ ω, h (Y ω) ∂P = ∑ a, P.real {ω | Y ω = a} * h a := by
  rw [← integral_map hY.aemeasurable (measurable_of_finite h).aestronglyMeasurable,
    integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [smul_eq_mul, map_measureReal_apply hY (measurableSet_singleton a)]
  rfl

theorem log_growthRate {o : Matrix (Fin k) (Fin k) ℝ} (ho : ∀ i j, 0 ≤ o i j)
    {p f : Fin k → ℝ} (hf : ∀ j, 0 ≤ f j) (hG : 0 < growthRate o p f) :
    Real.log (growthRate o p f) = ∑ i, p i * Real.log ((o *ᵥ f) i) := by
  have hne : ∀ i ∈ (univ : Finset (Fin k)), (o *ᵥ f) i ^ p i ≠ 0 :=
    Finset.prod_ne_zero_iff.mp hG.ne'
  unfold growthRate
  rw [Real.log_prod hne]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hc : (o *ᵥ f) i = 0
  · have h := hne i (mem_univ i)
    rw [hc] at h ⊢
    have hp : p i = 0 := by
      by_contra hp
      exact h (Real.zero_rpow hp)
    simp [hp]
  · exact Real.log_rpow (lt_of_le_of_ne (mulVec_nonneg ho hf i) (Ne.symm hc)) _

-- Proportional betting `f = p` has a positive growth rate.
theorem growthRate_self_pos {o : Matrix (Fin k) (Fin k) ℝ} (ho : ∀ i j, 0 ≤ o i j)
    (hdiag : ∀ i, 0 < o i i) {p : Fin k → ℝ} (hp : ∀ i, 0 ≤ p i) : 0 < growthRate o p p := by
  unfold growthRate
  refine Finset.prod_pos fun i _ => ?_
  rcases (hp i).lt_or_eq with h | h
  · have hle : o i i * p i ≤ (o *ᵥ p) i := by
      simp only [Matrix.mulVec, dotProduct]
      exact Finset.single_le_sum (f := fun j => o i j * p j)
        (fun j _ => mul_nonneg (ho i j) (hp j)) (mem_univ i)
    exact Real.rpow_pos_of_pos (lt_of_lt_of_le (mul_pos (hdiag i) h) hle) _
  · rw [← h, Real.rpow_zero]
    exact one_pos

theorem integral_log_lineageSize_one {X : ℕ → Ω → Fin k} (hX : ∀ t, Measurable (X t))
    {p : Fin k → ℝ} (hlaw : ∀ t i, P.real {ω | X t ω = i} = p i)
    (o : Matrix (Fin k) (Fin k) ℝ) (f : Fin k → ℝ) :
    ∫ ω, Real.log (lineageSize o f (X · ω) 1) ∂P = ∑ i, p i * Real.log ((o *ᵥ f) i) := by
  simp only [lineageSize, range_one, Finset.prod_singleton]
  rw [integral_comp_eq_sum (hX 0) (fun i => Real.log ((o *ᵥ f) i))]
  simp only [hlaw]

-- A strategy maximizes the growth rate exactly when its growth rate is positive and it
-- maximizes the expected logarithm `E[log W₁]` among the strategies of positive growth rate.
theorem forall_growthRate_le_iff {o : Matrix (Fin k) (Fin k) ℝ} (ho : ∀ i j, 0 ≤ o i j)
    (hdiag : ∀ i, 0 < o i i) {X : ℕ → Ω → Fin k} (hX : ∀ t, Measurable (X t))
    {p : StdSimplex ℝ (Fin k)} (hlaw : ∀ t i, P.real {ω | X t ω = i} = p.weights i)
    (f : StdSimplex ℝ (Fin k)) :
    (∀ g : StdSimplex ℝ (Fin k),
        growthRate o p.weights g.weights ≤ growthRate o p.weights f.weights) ↔
      0 < growthRate o p.weights f.weights ∧ ∀ g : StdSimplex ℝ (Fin k),
        0 < growthRate o p.weights g.weights →
        ∫ ω, Real.log (lineageSize o g.weights (X · ω) 1) ∂P ≤
          ∫ ω, Real.log (lineageSize o f.weights (X · ω) 1) ∂P := by
  simp only [integral_log_lineageSize_one hX hlaw]
  constructor
  · intro hmax
    have hpos : 0 < growthRate o p.weights f.weights :=
      lt_of_lt_of_le (growthRate_self_pos ho hdiag (fun i => p.weights_nonneg i)) (hmax p)
    refine ⟨hpos, fun g hg => ?_⟩
    rw [← log_growthRate ho (fun j => g.weights_nonneg j) hg,
      ← log_growthRate ho (fun j => f.weights_nonneg j) hpos]
    exact Real.log_le_log hg (hmax g)
  · rintro ⟨hpos, hlog⟩ g
    rcases (growthRate_nonneg ho (fun j => g.weights_nonneg j) (p := p.weights)).lt_or_eq
      with hg | hg
    · have h := hlog g hg
      rw [← log_growthRate ho (fun j => g.weights_nonneg j) hg,
        ← log_growthRate ho (fun j => f.weights_nonneg j) hpos] at h
      exact (Real.log_le_log_iff hg hpos).mp h
    · rw [← hg]
      exact hpos.le

end Kelly

/-! ### Two environments -/

section TwoEnvironments

open Finset

-- The linear expression `ℓ(p) = (1 - p) o₁₂ / (o₁₂ - o₁₁) + p o₂₂ / (o₂₂ - o₂₁)` of the Kelly
-- fraction, with the environments and phenotypes indexed by `0` and `1`.
noncomputable def kellyLinear (o : Matrix (Fin 2) (Fin 2) ℝ) (p : ℝ) : ℝ :=
  (1 - p) * o 0 1 / (o 0 1 - o 0 0) + p * o 1 1 / (o 1 1 - o 1 0)

/-- **Kelly fraction of the two-environment bet-hedging model.** With two environments and two
phenotypes, indexed `0` and `1`, a fitness matrix `o` and the probability `p` of environment `0`,
the Kelly fraction is `f_Kelly(p) = max 0 (min 1 ℓ(p))`, where
`ℓ(p) = (1 - p) o₀₁ / (o₀₁ - o₀₀) + p o₁₁ / (o₁₁ - o₁₀)` is `kellyLinear o p`, with `x / 0 = 0`.
So `f_Kelly(p)` is `ℓ(p)` when `0 ≤ ℓ(p) ≤ 1`, `0` when `ℓ(p) < 0` and `1` when `ℓ(p) > 1`.

Source: O. Tal and T. D. Tran, "Adaptive bet-hedging revisited: considerations of risk and time
horizon", Bulletin of Mathematical Biology 82 (2020), Article 50, Appendix A. -/
noncomputable def kellyFraction (o : Matrix (Fin 2) (Fin 2) ℝ) (p : ℝ) : ℝ :=
  max 0 (min 1 (kellyLinear o p))

-- `ℓ(p)` in the coordinates `u = o₀₁`, `v = o₁₀`, `a = o₀₀ - o₀₁`, `b = o₁₁ - o₁₀`.
private noncomputable def lin (u v a b p : ℝ) : ℝ := p * (v + b) / b - (1 - p) * u / a

private noncomputable def clampK (u v a b p : ℝ) : ℝ := max 0 (min 1 (lin u v a b p))

variable {u v a b p f : ℝ}

private lemma clampK_mem (u v a b p : ℝ) : clampK u v a b p ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private lemma clampK_of_nonpos (h : lin u v a b p ≤ 0) : clampK u v a b p = 0 :=
  max_eq_left ((min_le_right _ _).trans h)

private lemma clampK_of_one_le (h : 1 ≤ lin u v a b p) : clampK u v a b p = 1 := by
  unfold clampK
  rw [min_eq_left h]
  exact max_eq_right zero_le_one

private lemma clampK_of_mem (h0 : 0 ≤ lin u v a b p) (h1 : lin u v a b p ≤ 1) :
    clampK u v a b p = lin u v a b p := by
  unfold clampK
  rw [min_eq_right h1]
  exact max_eq_right h0

private lemma lin_zero (ha : 0 < a) (hu : 0 ≤ u) : lin u v a b 0 ≤ 0 := by
  unfold lin
  simp only [zero_mul, zero_div, sub_zero, one_mul, zero_sub, neg_nonpos]
  exact div_nonneg hu ha.le

private lemma lin_one (hb : 0 < b) (hv : 0 ≤ v) : 1 ≤ lin u v a b 1 := by
  unfold lin
  simp only [one_mul, sub_self, zero_mul, zero_div, sub_zero]
  rw [le_div_iff₀ hb]
  linarith

-- The value of the first mean fitness at an interior Kelly fraction.
private lemma fit0_lin (ha : 0 < a) (hb : 0 < b) :
    u + a * lin u v a b p = p * (a * (v + b) + b * u) / b := by
  unfold lin
  field_simp
  ring

private lemma fit1_lin (ha : 0 < a) (hb : 0 < b) :
    v + b - b * lin u v a b p = (1 - p) * (a * (v + b) + b * u) / a := by
  unfold lin
  field_simp
  ring

-- Kuhn–Tucker inequality for the clamped Kelly fraction.
private lemma ratio_le (hu : 0 ≤ u) (hv : 0 ≤ v) (ha : 0 < a) (hb : 0 < b) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1)
    (hf0 : 0 ≤ f) (hf1 : f ≤ 1) :
    p * (u + a * f) / (u + a * clampK u v a b p) +
      (1 - p) * (v + b - b * f) / (v + b - b * clampK u v a b p) ≤ 1 := by
  set ℓ := lin u v a b p with hℓ
  have hvb : 0 < v + b := by linarith
  rcases le_or_gt ℓ 0 with hl | hl
  · rw [clampK_of_nonpos hl, mul_zero, add_zero, mul_zero, sub_zero]
    rcases hu.lt_or_eq with hu' | hu'
    · -- `p a (v + b) ≤ (1 - p) b u`
      have key : p * a * (v + b) ≤ (1 - p) * b * u := by
        have h := hl
        rw [hℓ, lin, sub_nonpos, div_le_div_iff₀ hb ha] at h
        nlinarith
      rw [div_add_div _ _ hu'.ne' hvb.ne', div_le_one (mul_pos hu' hvb)]
      nlinarith [mul_nonneg hf0 (sub_nonneg.mpr key)]
    · subst hu'
      have hp : p = 0 := by
        have h := hl
        rw [hℓ, lin] at h
        simp only [mul_zero, zero_div, sub_zero] at h
        have : 0 ≤ p * (v + b) / b := div_nonneg (mul_nonneg hp0 hvb.le) hb.le
        have h' : p * (v + b) / b = 0 := le_antisymm h this
        rcases (div_eq_zero_iff.mp h') with h'' | h''
        · rcases mul_eq_zero.mp h'' with h3 | h3
          · exact h3
          · linarith
        · linarith
      subst hp
      simp only [zero_mul, zero_div, sub_zero, one_mul, zero_add]
      exact div_le_one_of_le₀ (by nlinarith) hvb.le
  rcases le_or_gt 1 ℓ with hl1 | hl1
  · rw [clampK_of_one_le hl1, mul_one, mul_one]
    have hvb' : v + b - b = v := by ring
    rw [hvb']
    rcases hv.lt_or_eq with hv' | hv'
    · have key : (1 - p) * b * (u + a) ≤ p * a * v := by
        have h := hl1
        rw [hℓ, lin, le_sub_iff_add_le, le_div_iff₀ hb] at h
        have hw : (1 - p) * u / a * a = (1 - p) * u := div_mul_cancel₀ _ ha.ne'
        nlinarith [mul_le_mul_of_nonneg_left h ha.le]
      have hua : 0 < u + a := by linarith
      rw [div_add_div _ _ hua.ne' hv'.ne', div_le_one (mul_pos hua hv')]
      nlinarith [mul_nonneg (sub_nonneg.mpr hf1) (sub_nonneg.mpr key)]
    · subst hv'
      have hp : p = 1 := by
        have h := hl1
        rw [hℓ, lin] at h
        simp only [zero_add] at h
        rw [mul_div_assoc, div_self hb.ne', mul_one] at h
        have : 0 ≤ (1 - p) * u / a := div_nonneg (mul_nonneg (by linarith) hu) ha.le
        linarith
      subst hp
      simp only [one_mul, sub_self, zero_mul, zero_div, add_zero]
      exact div_le_one_of_le₀ (by nlinarith) (by linarith)
  · -- interior: `0 < p < 1` and the ratio is `1`
    have hp0' : 0 < p := by
      rcases hp0.lt_or_eq with h | h
      · exact h
      · subst h
        exact absurd (lin_zero ha hu) (not_le.mpr hl)
    have hp1' : p < 1 := by
      rcases hp1.lt_or_eq with h | h
      · exact h
      · subst h
        exact absurd (lin_one (u := u) (a := a) hb hv) (not_le.mpr hl1)
    rw [clampK_of_mem hl.le hl1.le, fit0_lin ha hb, fit1_lin ha hb]
    have hΔ : 0 < a * (v + b) + b * u := by positivity
    apply le_of_eq
    field_simp
    ring

private lemma fit0_pos (hu : 0 ≤ u) (hv : 0 ≤ v) (ha : 0 < a) (hb : 0 < b) (hp : 0 < p) :
    0 < u + a * clampK u v a b p := by
  rcases hu.lt_or_eq with hu' | hu'
  · have := (clampK_mem u v a b p).1
    positivity
  · subst hu'
    have hl : 0 < lin 0 v a b p := by
      unfold lin
      simp only [mul_zero, zero_div, sub_zero]
      have : 0 < v + b := by linarith
      positivity
    have : 0 < clampK 0 v a b p := by
      unfold clampK
      exact lt_max_of_lt_right (lt_min one_pos hl)
    simp only [zero_add]
    positivity

private lemma fit1_pos (hu : 0 ≤ u) (hv : 0 ≤ v) (ha : 0 < a) (hb : 0 < b) (hp : p < 1) :
    0 < v + b - b * clampK u v a b p := by
  have hF := clampK_mem u v a b p
  rcases hv.lt_or_eq with hv' | hv'
  · nlinarith [hF.2]
  · subst hv'
    have hl : lin u 0 a b p < 1 := by
      unfold lin
      rw [zero_add, mul_div_assoc, div_self hb.ne', mul_one]
      have : 0 ≤ (1 - p) * u / a := div_nonneg (mul_nonneg (by linarith) hu) ha.le
      linarith
    have : clampK u 0 a b p < 1 := by
      unfold clampK
      exact max_lt one_pos ((min_le_right _ _).trans_lt hl)
    nlinarith

-- The Kuhn–Tucker inequality is an equality for every `f` exactly in the bet-hedging region.
private lemma ratio_eq_one_iff (hu : 0 ≤ u) (hv : 0 ≤ v) (ha : 0 < a) (hb : 0 < b) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) :
    (∀ f ∈ Set.Icc (0 : ℝ) 1, p * (u + a * f) / (u + a * clampK u v a b p) +
        (1 - p) * (v + b - b * f) / (v + b - b * clampK u v a b p) = 1) ↔
      0 < p ∧ p < 1 ∧ 0 ≤ lin u v a b p ∧ lin u v a b p ≤ 1 := by
  have hvb : 0 < v + b := by linarith
  constructor
  · intro H
    have hp0' : 0 < p := by
      rcases hp0.lt_or_eq with h | h
      · exact h
      · subst h
        have h1 := H 1 ⟨zero_le_one, le_rfl⟩
        rw [clampK_of_nonpos (lin_zero ha hu)] at h1
        simp only [zero_mul, zero_div, sub_zero, one_mul, zero_add, mul_zero, mul_one] at h1
        rw [div_eq_one_iff_eq hvb.ne'] at h1
        linarith
    have hp1' : p < 1 := by
      rcases hp1.lt_or_eq with h | h
      · exact h
      · subst h
        have h0 := H 0 ⟨le_rfl, zero_le_one⟩
        rw [clampK_of_one_le (lin_one (u := u) (a := a) hb hv)] at h0
        simp only [mul_zero, add_zero, one_mul, sub_self, zero_mul, zero_div, mul_one,
          sub_zero] at h0
        rw [div_eq_one_iff_eq (by linarith)] at h0
        linarith
    refine ⟨hp0', hp1', ?_, ?_⟩
    · by_contra hl
      push Not at hl
      have hu' : 0 < u := by
        rcases hu.lt_or_eq with h | h
        · exact h
        · subst h
          have : 0 ≤ lin 0 v a b p := by
            unfold lin
            simp only [mul_zero, zero_div, sub_zero]
            positivity
          linarith
      have key : p * a * (v + b) < (1 - p) * b * u := by
        have h := hl
        rw [lin, sub_neg, div_lt_div_iff₀ hb ha] at h
        nlinarith
      have h1 := H 1 ⟨zero_le_one, le_rfl⟩
      rw [clampK_of_nonpos hl.le, mul_zero, add_zero, mul_zero, sub_zero,
        div_add_div _ _ hu'.ne' hvb.ne', div_eq_one_iff_eq (mul_pos hu' hvb).ne'] at h1
      nlinarith
    · by_contra hl
      push Not at hl
      have hv' : 0 < v := by
        rcases hv.lt_or_eq with h | h
        · exact h
        · subst h
          have : lin u 0 a b p ≤ 1 := by
            unfold lin
            rw [zero_add, mul_div_assoc, div_self hb.ne', mul_one]
            have : 0 ≤ (1 - p) * u / a := div_nonneg (mul_nonneg (by linarith) hu) ha.le
            linarith
          linarith
      have key : (1 - p) * b * (u + a) < p * a * v := by
        have h := hl
        rw [lin, lt_sub_iff_add_lt, lt_div_iff₀ hb] at h
        have hw : (1 - p) * u / a * a = (1 - p) * u := div_mul_cancel₀ _ ha.ne'
        nlinarith [mul_lt_mul_of_pos_left h ha]
      have hua : 0 < u + a := by linarith
      have h0 := H 0 ⟨le_rfl, zero_le_one⟩
      rw [clampK_of_one_le hl.le, mul_one, mul_one, mul_zero, add_zero, mul_zero, sub_zero,
        show v + b - b = v by ring, div_add_div _ _ hua.ne' hv'.ne',
        div_eq_one_iff_eq (mul_pos hua hv').ne'] at h0
      nlinarith
  · rintro ⟨hp0', hp1', hl0, hl1⟩ f _
    rw [clampK_of_mem hl0 hl1, fit0_lin ha hb, fit1_lin ha hb]
    have hΔ : 0 < a * (v + b) + b * u := by positivity
    have : 0 < 1 - p := by linarith
    field_simp
    ring

-- The clamped Kelly fraction is the unique maximizer of the two-environment growth rate.
private lemma rpow_le_clampK (hu : 0 ≤ u) (hv : 0 ≤ v) (ha : 0 < a) (hb : 0 < b) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (hf0 : 0 ≤ f) (hf1 : f ≤ 1) :
    (u + a * f) ^ p * (v + b - b * f) ^ (1 - p) ≤
      (u + a * clampK u v a b p) ^ p * (v + b - b * clampK u v a b p) ^ (1 - p) ∧
    ((u + a * f) ^ p * (v + b - b * f) ^ (1 - p) =
      (u + a * clampK u v a b p) ^ p * (v + b - b * clampK u v a b p) ^ (1 - p) →
        f = clampK u v a b p) := by
  set F := clampK u v a b p with hF
  have hFm := clampK_mem u v a b p
  have hx0 : 0 ≤ u + a * f := by positivity
  have hx1 : 0 ≤ v + b - b * f := by nlinarith
  rcases hp0.lt_or_eq with hp0' | hp0'
  · rcases hp1.lt_or_eq with hp1' | hp1'
    · have hc0 := fit0_pos hu hv ha hb hp0' (v := v)
      have hc1 := fit1_pos hu hv ha hb hp1' (u := u) (a := a)
      rw [← hF] at hc0 hc1
      set c0 := u + a * F
      set c1 := v + b - b * F
      set α0 := (u + a * f) / c0
      set α1 := (v + b - b * f) / c1
      have hα0 : 0 ≤ α0 := div_nonneg hx0 hc0.le
      have hα1 : 0 ≤ α1 := div_nonneg hx1 hc1.le
      have hsplit : (u + a * f) ^ p * (v + b - b * f) ^ (1 - p) =
          (α0 ^ p * α1 ^ (1 - p)) * (c0 ^ p * c1 ^ (1 - p)) := by
        have e0 : u + a * f = α0 * c0 := (div_mul_cancel₀ _ hc0.ne').symm
        have e1 : v + b - b * f = α1 * c1 := (div_mul_cancel₀ _ hc1.ne').symm
        rw [e0, e1, Real.mul_rpow hα0 hc0.le, Real.mul_rpow hα1 hc1.le]
        ring
      have hamgm : α0 ^ p * α1 ^ (1 - p) ≤ p * α0 + (1 - p) * α1 :=
        Real.geom_mean_le_arith_mean2_weighted hp0'.le (by linarith) hα0 hα1 (by ring)
      have hratio : p * α0 + (1 - p) * α1 ≤ 1 := by
        have := ratio_le hu hv ha hb hp0 hp1 hf0 hf1
        simpa only [α0, α1, mul_div_assoc] using this
      have hGF : 0 < c0 ^ p * c1 ^ (1 - p) := by positivity
      refine ⟨?_, fun heq => ?_⟩
      · rw [hsplit]
        calc α0 ^ p * α1 ^ (1 - p) * (c0 ^ p * c1 ^ (1 - p)) ≤ 1 * (c0 ^ p * c1 ^ (1 - p)) :=
              mul_le_mul_of_nonneg_right (hamgm.trans hratio) hGF.le
          _ = c0 ^ p * c1 ^ (1 - p) := one_mul _
      · rw [hsplit] at heq
        have hone : α0 ^ p * α1 ^ (1 - p) = 1 := by
          have := mul_right_cancel₀ hGF.ne' (heq.trans (one_mul _).symm)
          exact this
        have heqα : α0 = α1 := by
          by_contra hne
          have hlt := (Real.geom_mean_lt_arith_mean2_weighted_iff_of_pos (w₁ := p) (w₂ := 1 - p)
            hp0' (sub_pos.mpr hp1') hα0 hα1 (by ring)).mpr hne
          linarith
        rw [← heqα] at hone
        have hα0pos : 0 < α0 := by
          rcases hα0.lt_or_eq with h | h
          · exact h
          · rw [← h, Real.zero_rpow hp0'.ne', zero_mul] at hone
            exact absurd hone zero_ne_one
        rw [← Real.rpow_add hα0pos, add_sub_cancel, Real.rpow_one] at hone
        have : u + a * f = c0 := by
          have := (div_eq_one_iff_eq hc0.ne').mp hone
          exact this
        have : a * f = a * F := by
          simp only [c0] at this
          linarith
        exact mul_left_cancel₀ ha.ne' this
    · -- `p = 1`
      subst hp1'
      have hF1 : F = 1 := clampK_of_one_le (lin_one hb hv)
      rw [hF1]
      simp only [sub_self, Real.rpow_zero, mul_one, Real.rpow_one]
      refine ⟨by nlinarith, fun h => by nlinarith⟩
  · -- `p = 0`
    subst hp0'
    have hF0 : F = 0 := clampK_of_nonpos (lin_zero ha hu)
    rw [hF0]
    simp only [Real.rpow_zero, one_mul, sub_zero, Real.rpow_one, mul_zero]
    refine ⟨by nlinarith, fun h => by nlinarith⟩

private lemma kellyLinear_eq_lin (o : Matrix (Fin 2) (Fin 2) ℝ) (p : ℝ) :
    kellyLinear o p = lin (o 0 1) (o 1 0) (o 0 0 - o 0 1) (o 1 1 - o 1 0) p := by
  simp only [kellyLinear, lin]
  rw [show o 1 0 + (o 1 1 - o 1 0) = o 1 1 by ring,
    show o 0 1 - o 0 0 = -(o 0 0 - o 0 1) by ring, div_neg]
  ring

private lemma kellyFraction_eq_clampK (o : Matrix (Fin 2) (Fin 2) ℝ) (p : ℝ) :
    kellyFraction o p = clampK (o 0 1) (o 1 0) (o 0 0 - o 0 1) (o 1 1 - o 1 0) p := by
  rw [kellyFraction, clampK, kellyLinear_eq_lin]

private theorem mulVec_two_zero (o : Matrix (Fin 2) (Fin 2) ℝ) (f : ℝ) :
    (o *ᵥ ![f, 1 - f]) 0 = o 0 1 + (o 0 0 - o 0 1) * f := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

private theorem mulVec_two_one (o : Matrix (Fin 2) (Fin 2) ℝ) (f : ℝ) :
    (o *ᵥ ![f, 1 - f]) 1 = o 1 0 + (o 1 1 - o 1 0) - (o 1 1 - o 1 0) * f := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

theorem growthRate_two (o : Matrix (Fin 2) (Fin 2) ℝ) (p f : ℝ) :
    growthRate o ![p, 1 - p] ![f, 1 - f] =
      (o *ᵥ ![f, 1 - f]) 0 ^ p * (o *ᵥ ![f, 1 - f]) 1 ^ (1 - p) := by
  simp [growthRate, Fin.prod_univ_two]

theorem kellyFraction_mem_Icc (o : Matrix (Fin 2) (Fin 2) ℝ) (p : ℝ) :
    kellyFraction o p ∈ Set.Icc (0 : ℝ) 1 := by
  rw [kellyFraction_eq_clampK]
  exact clampK_mem _ _ _ _ _

theorem mulVec_kellyFraction_zero_pos {o : Matrix (Fin 2) (Fin 2) ℝ} (ho : ∀ i j, 0 ≤ o i j)
    (h0 : o 0 1 < o 0 0) (h1 : o 1 0 < o 1 1) {p : ℝ} (hp : 0 < p) :
    0 < (o *ᵥ ![kellyFraction o p, 1 - kellyFraction o p]) 0 := by
  rw [mulVec_two_zero, kellyFraction_eq_clampK]
  exact fit0_pos (ho 0 1) (ho 1 0) (sub_pos.mpr h0) (sub_pos.mpr h1) hp

theorem mulVec_kellyFraction_one_pos {o : Matrix (Fin 2) (Fin 2) ℝ} (ho : ∀ i j, 0 ≤ o i j)
    (h0 : o 0 1 < o 0 0) (h1 : o 1 0 < o 1 1) {p : ℝ} (hp : p < 1) :
    0 < (o *ᵥ ![kellyFraction o p, 1 - kellyFraction o p]) 1 := by
  rw [mulVec_two_one, kellyFraction_eq_clampK]
  exact fit1_pos (ho 0 1) (ho 1 0) (sub_pos.mpr h0) (sub_pos.mpr h1) hp

-- The Kuhn–Tucker inequality of the Kelly fraction: `p ō₁(f) / ō₁(f*) + (1 - p) ō₂(f) / ō₂(f*)
-- ≤ 1` for every `f ∈ [0, 1]`, where `f*` is the Kelly fraction.
theorem kellyFraction_ratio_le {o : Matrix (Fin 2) (Fin 2) ℝ} (ho : ∀ i j, 0 ≤ o i j)
    (h0 : o 0 1 < o 0 0) (h1 : o 1 0 < o 1 1) {p f : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hf0 : 0 ≤ f) (hf1 : f ≤ 1) :
    p * ((o *ᵥ ![f, 1 - f]) 0 / (o *ᵥ ![kellyFraction o p, 1 - kellyFraction o p]) 0) +
      (1 - p) * ((o *ᵥ ![f, 1 - f]) 1 /
        (o *ᵥ ![kellyFraction o p, 1 - kellyFraction o p]) 1) ≤ 1 := by
  rw [mulVec_two_zero, mulVec_two_zero, mulVec_two_one, mulVec_two_one, kellyFraction_eq_clampK,
    ← mul_div_assoc, ← mul_div_assoc]
  exact ratio_le (ho 0 1) (ho 1 0) (sub_pos.mpr h0) (sub_pos.mpr h1) hp0 hp1 hf0 hf1

private theorem eq_of_mulVec_two_zero_eq {o : Matrix (Fin 2) (Fin 2) ℝ} (h0 : o 0 1 < o 0 0)
    {f g : ℝ}
    (h : (o *ᵥ ![f, 1 - f]) 0 = (o *ᵥ ![g, 1 - g]) 0) : f = g := by
  rw [mulVec_two_zero, mulVec_two_zero] at h
  exact mul_left_cancel₀ (sub_pos.mpr h0).ne' (by linarith)

private theorem eq_of_mulVec_two_one_eq {o : Matrix (Fin 2) (Fin 2) ℝ} (h1 : o 1 0 < o 1 1)
    {f g : ℝ}
    (h : (o *ᵥ ![f, 1 - f]) 1 = (o *ᵥ ![g, 1 - g]) 1) : f = g := by
  rw [mulVec_two_one, mulVec_two_one] at h
  exact mul_left_cancel₀ (sub_pos.mpr h1).ne' (by linarith)

private theorem mulVec_two_nonneg {o : Matrix (Fin 2) (Fin 2) ℝ} (ho : ∀ i j, 0 ≤ o i j) {f : ℝ}
    (hf0 : 0 ≤ f) (hf1 : f ≤ 1) (i : Fin 2) : 0 ≤ (o *ᵥ ![f, 1 - f]) i :=
  mulVec_nonneg ho (fun j => by fin_cases j <;> simp [hf0, hf1]) i

theorem kellyLinear_sub (o : Matrix (Fin 2) (Fin 2) ℝ) (h0 : o 0 1 < o 0 0) (h1 : o 1 0 < o 1 1)
    (p p' : ℝ) :
    kellyLinear o p - kellyLinear o p' =
      (p - p') * (o 1 1 / (o 1 1 - o 1 0) + o 0 1 / (o 0 0 - o 0 1)) := by
  have ha : o 0 0 - o 0 1 ≠ 0 := (sub_pos.mpr h0).ne'
  have ha' : o 0 1 - o 0 0 ≠ 0 := (sub_neg.mpr h0).ne
  have hb : o 1 1 - o 1 0 ≠ 0 := (sub_pos.mpr h1).ne'
  simp only [kellyLinear]
  field_simp
  ring

-- The linear expression of the Kelly fraction is strictly increasing in the probability of the
-- first environment.
theorem kellyLinear_strictMono {o : Matrix (Fin 2) (Fin 2) ℝ} (ho : ∀ i j, 0 ≤ o i j)
    (h0 : o 0 1 < o 0 0) (h1 : o 1 0 < o 1 1) : StrictMono (kellyLinear o) := by
  intro p p' hpp'
  have hslope : 0 < o 1 1 / (o 1 1 - o 1 0) + o 0 1 / (o 0 0 - o 0 1) := by
    have : 0 < o 1 1 / (o 1 1 - o 1 0) :=
      div_pos (lt_of_le_of_lt (ho 1 0) h1) (sub_pos.mpr h1)
    have : 0 ≤ o 0 1 / (o 0 0 - o 0 1) := div_nonneg (ho 0 1) (sub_pos.mpr h0).le
    linarith
  have := kellyLinear_sub o h0 h1 p' p
  nlinarith

theorem kellyFraction_eq_zero {o : Matrix (Fin 2) (Fin 2) ℝ} (ho : ∀ i j, 0 ≤ o i j)
    (h0 : o 0 1 < o 0 0) (h1 : o 1 0 < o 1 1) {pMinus p : ℝ} (hl : kellyLinear o pMinus = 0)
    (hp : p ≤ pMinus) : kellyFraction o p = 0 := by
  have := (kellyLinear_strictMono ho h0 h1).monotone hp
  exact max_eq_left ((min_le_right _ _).trans (this.trans hl.le))

theorem kellyFraction_eq_one {o : Matrix (Fin 2) (Fin 2) ℝ} (ho : ∀ i j, 0 ≤ o i j)
    (h0 : o 0 1 < o 0 0) (h1 : o 1 0 < o 1 1) {pPlus p : ℝ} (hl : kellyLinear o pPlus = 1)
    (hp : pPlus ≤ p) : kellyFraction o p = 1 := by
  have := (kellyLinear_strictMono ho h0 h1).monotone hp
  unfold kellyFraction
  rw [min_eq_left (hl.symm.le.trans this)]
  exact max_eq_right zero_le_one

theorem kellyFraction_eq_kellyLinear {o : Matrix (Fin 2) (Fin 2) ℝ} (ho : ∀ i j, 0 ≤ o i j)
    (h0 : o 0 1 < o 0 0) (h1 : o 1 0 < o 1 1) {pMinus pPlus p : ℝ}
    (hlMinus : kellyLinear o pMinus = 0)
    (hlPlus : kellyLinear o pPlus = 1) (hp : p ∈ Set.Icc pMinus pPlus) :
    kellyFraction o p = kellyLinear o p := by
  have hMinus := (kellyLinear_strictMono ho h0 h1).monotone hp.1
  have hPlus := (kellyLinear_strictMono ho h0 h1).monotone hp.2
  unfold kellyFraction
  rw [min_eq_right (hPlus.trans hlPlus.le)]
  exact max_eq_right (hlMinus.symm.le.trans hMinus)

-- The Kuhn–Tucker inequality is an equality for every strategy exactly when `0 < p < 1` and the
-- linear expression lies in `[0, 1]`.
theorem kellyFraction_ratio_eq_one_iff {o : Matrix (Fin 2) (Fin 2) ℝ} (ho : ∀ i j, 0 ≤ o i j)
    (h0 : o 0 1 < o 0 0) (h1 : o 1 0 < o 1 1) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (∀ f ∈ Set.Icc (0 : ℝ) 1,
      p * ((o *ᵥ ![f, 1 - f]) 0 / (o *ᵥ ![kellyFraction o p, 1 - kellyFraction o p]) 0) +
        (1 - p) * ((o *ᵥ ![f, 1 - f]) 1 /
          (o *ᵥ ![kellyFraction o p, 1 - kellyFraction o p]) 1) = 1) ↔
      0 < p ∧ p < 1 ∧ 0 ≤ kellyLinear o p ∧ kellyLinear o p ≤ 1 := by
  simp only [mulVec_two_zero, mulVec_two_one, kellyFraction_eq_clampK, kellyLinear_eq_lin,
    ← mul_div_assoc]
  exact ratio_eq_one_iff (ho 0 1) (ho 1 0) (sub_pos.mpr h0) (sub_pos.mpr h1) hp0 hp1

-- The Kelly fraction is the unique maximizer of the two-environment growth rate over `[0, 1]`.
theorem growthRate_two_le_kellyFraction {o : Matrix (Fin 2) (Fin 2) ℝ} (ho : ∀ i j, 0 ≤ o i j)
    (h0 : o 0 1 < o 0 0) (h1 : o 1 0 < o 1 1) {p f : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hf0 : 0 ≤ f) (hf1 : f ≤ 1) :
    growthRate o ![p, 1 - p] ![f, 1 - f] ≤
        growthRate o ![p, 1 - p] ![kellyFraction o p, 1 - kellyFraction o p] ∧
      (growthRate o ![p, 1 - p] ![f, 1 - f] =
          growthRate o ![p, 1 - p] ![kellyFraction o p, 1 - kellyFraction o p] →
        f = kellyFraction o p) := by
  simp only [growthRate_two, mulVec_two_zero, mulVec_two_one, kellyFraction_eq_clampK]
  exact rpow_le_clampK (ho 0 1) (ho 1 0) (sub_pos.mpr h0) (sub_pos.mpr h1) hp0 hp1 hf0 hf1

private lemma weights_two (g : StdSimplex ℝ (Fin 2)) :
    ⇑g.weights = ![g.weights 0, 1 - g.weights 0] := by
  have h := g.total_fin_two
  funext i
  fin_cases i
  · simp
  · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linarith

-- For two environments with `P(X = 0) = p`, the Kelly strategies, the maximizers of the growth
-- rate over the simplex, are exactly the strategies whose first coordinate is the Kelly fraction.
theorem forall_growthRate_two_le_iff {o : Matrix (Fin 2) (Fin 2) ℝ} (ho : ∀ i j, 0 ≤ o i j)
    (h0 : o 0 1 < o 0 0) (h1 : o 1 0 < o 1 1) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (f : StdSimplex ℝ (Fin 2)) :
    (∀ g : StdSimplex ℝ (Fin 2),
        growthRate o ![p, 1 - p] g.weights ≤ growthRate o ![p, 1 - p] f.weights) ↔
      f.weights 0 = kellyFraction o p := by
  have hmem : ∀ g : StdSimplex ℝ (Fin 2), 0 ≤ g.weights 0 ∧ g.weights 0 ≤ 1 := fun g =>
    ⟨g.weights_nonneg 0, by linarith [g.total_fin_two, g.weights_nonneg 1]⟩
  have hK := kellyFraction_mem_Icc o p
  set κ : StdSimplex ℝ (Fin 2) := StdSimplex.duple 0 1 hK.1 (sub_nonneg.mpr hK.2)
    (add_sub_cancel _ _) with hκ
  have hκ0 : κ.weights 0 = kellyFraction o p := by
    simp [hκ, StdSimplex.duple]
  constructor
  · intro hmax
    have hle := hmax κ
    rw [weights_two κ, weights_two f, hκ0] at hle
    have hge := (growthRate_two_le_kellyFraction ho h0 h1 hp0 hp1 (hmem f).1 (hmem f).2).1
    exact (growthRate_two_le_kellyFraction ho h0 h1 hp0 hp1 (hmem f).1 (hmem f).2).2
      (le_antisymm hge hle)
  · intro hf g
    rw [weights_two g, weights_two f, hf]
    exact (growthRate_two_le_kellyFraction ho h0 h1 hp0 hp1 (hmem g).1 (hmem g).2).1

end TwoEnvironments

/-! ### Fair randomization of the initial sizes -/

section FairRandomization

open Set

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {W₀ V₀ : Ω → ℝ} {L : ℝ}

-- The uniform law on `[0, L]`.
local notation "U" L => ProbabilityTheory.cond (volume : Measure ℝ) (Icc (0 : ℝ) L)

private lemma volume_Icc_zero (L : ℝ) : volume (Icc (0 : ℝ) L) = ENNReal.ofReal L := by
  rw [Real.volume_Icc, sub_zero]

private lemma unif_apply {t : Set ℝ} (ht : MeasurableSet t) :
    (U L) t = (ENNReal.ofReal L)⁻¹ * volume (Icc 0 L ∩ t) := by
  rw [cond_apply' ht, volume_Icc_zero L]

private lemma unif_isProb (hL : 0 < L) : IsProbabilityMeasure (U L) := by
  constructor
  rw [unif_apply MeasurableSet.univ, inter_univ, volume_Icc_zero L]
  exact ENNReal.inv_mul_cancel (by simpa using hL) ENNReal.ofReal_ne_top

private lemma unif_singleton (x : ℝ) : (U L) {x} = 0 := by
  rw [unif_apply (measurableSet_singleton x)]
  have : volume (Icc (0 : ℝ) L ∩ {x}) = 0 :=
    measure_mono_null inter_subset_right (Real.volume_singleton)
  rw [this, mul_zero]

-- Joint law of two independent uniform initial sizes.
private lemma map_pair (hW : pdf.IsUniform W₀ (Icc 0 L) P) (hV : pdf.IsUniform V₀ (Icc 0 L) P)
    (hWV : IndepFun W₀ V₀ P) :
    P.map (fun ω => (W₀ ω, V₀ ω)) = (U L).prod (U L) := by
  rw [(indepFun_iff_map_prod_eq_prod_map_map hW.aemeasurable hV.aemeasurable).mp hWV,
    hW.map_eq, hV.map_eq]

private lemma measure_pair (hW : pdf.IsUniform W₀ (Icc 0 L) P) (hV : pdf.IsUniform V₀ (Icc 0 L) P)
    (hWV : IndepFun W₀ V₀ P) (hWm : Measurable W₀) (hVm : Measurable V₀) {S : Set (ℝ × ℝ)}
    (hS : MeasurableSet S) :
    P {ω | (W₀ ω, V₀ ω) ∈ S} = ((U L).prod (U L)) S := by
  rw [← map_pair hW hV hWV, Measure.map_apply (hWm.prodMk hVm) hS]
  rfl

private lemma unif_Iio_le (hL : 0 < L) (c : ℝ) : (U L) (Iio c) ≤ ENNReal.ofReal (c / L) := by
  rw [unif_apply measurableSet_Iio]
  rcases le_or_gt c 0 with hc | hc
  · have : Icc (0 : ℝ) L ∩ Iio c = ∅ := by
      ext x
      simp only [mem_inter_iff, mem_Icc, mem_Iio, mem_empty_iff_false, iff_false, not_and,
        not_lt]
      intro h
      linarith [h.1]
    rw [this, measure_empty, mul_zero]
    positivity
  · calc (ENNReal.ofReal L)⁻¹ * volume (Icc 0 L ∩ Iio c)
        ≤ (ENNReal.ofReal L)⁻¹ * volume (Ico 0 c) := by
          gcongr
          intro x hx
          exact ⟨hx.1.1, hx.2⟩
      _ = ENNReal.ofReal (c / L) := by
          rw [Real.volume_Ico, sub_zero, ENNReal.ofReal_div_of_pos hL, ENNReal.div_eq_inv_mul]

private lemma integrable_id_unif (hL : 0 < L) : Integrable (fun x : ℝ => x) (U L) := by
  have h : IntegrableOn (fun x : ℝ => x) (Icc 0 L) := continuous_id.integrableOn_Icc
  have hne : volume (Icc (0 : ℝ) L) ≠ 0 := by
    rw [volume_Icc_zero]
    simpa using hL
  exact (h.smul_measure (ENNReal.inv_ne_top.mpr hne))

private lemma integral_id_unif (hL : 0 < L) : ∫ x, x ∂(U L) = L / 2 := by
  have := pdf.IsUniform.integral_of_Icc hL (pdf.IsUniform.cond (μ := volume) (s := Icc 0 L))
  simpa using this

-- A uniform initial size beats a uniform opponent scaled by `b / a` with probability at most
-- `a / (2 b)`, strictly so when `a > b`.
private lemma prob_lt_le (hW : pdf.IsUniform W₀ (Icc 0 L) P) (hV : pdf.IsUniform V₀ (Icc 0 L) P)
    (hWV : IndepFun W₀ V₀ P) (hWm : Measurable W₀) (hVm : Measurable V₀) (hL : 0 < L)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    P.real {ω | b * V₀ ω < a * W₀ ω} ≤ a / (2 * b) ∧
      (b < a → P.real {ω | b * V₀ ω < a * W₀ ω} < a / (2 * b)) := by
  have hU := unif_isProb hL
  set S : Set (ℝ × ℝ) := {q | b * q.2 < a * q.1} with hS
  have hSm : MeasurableSet S :=
    measurableSet_lt (measurable_const.mul measurable_snd) (measurable_const.mul measurable_fst)
  have hP : P {ω | b * V₀ ω < a * W₀ ω} = ∫⁻ w, (U L) (Iio (a * w / b)) ∂(U L) := by
    have := measure_pair hW hV hWV hWm hVm hSm
    simp only [hS, mem_ofPred_eq] at this
    rw [this, Measure.prod_apply hSm]
    refine lintegral_congr fun w => ?_
    congr 1
    ext v
    simp only [mem_preimage, mem_ofPred_eq, mem_Iio, hS]
    rw [lt_div_iff₀ hb, mul_comm v b]
  set f : ℝ → ℝ≥0∞ := fun w => (U L) (Iio (a * w / b)) with hf
  set g : ℝ → ℝ≥0∞ := fun w => ENNReal.ofReal (a * w / b / L) with hg
  have hfg : ∀ w, f w ≤ g w := fun w => unif_Iio_le hL _
  have hgint : ∫⁻ w, g w ∂(U L) = ENNReal.ofReal (a / (2 * b)) := by
    have hint : Integrable (fun w : ℝ => a * w / b / L) (U L) :=
      (((integrable_id_unif hL).const_mul a).div_const b).div_const L
    have hnn : 0 ≤ᵐ[U L] fun w : ℝ => a * w / b / L := by
      filter_upwards [ae_cond_mem (μ := volume) (measurableSet_Icc : MeasurableSet (Icc (0:ℝ) L))]
        with w hw
      exact div_nonneg (div_nonneg (mul_nonneg ha hw.1) hb.le) hL.le
    rw [hg, ← ofReal_integral_eq_lintegral_ofReal hint hnn]
    congr 1
    simp_rw [div_div, mul_div_assoc]
    rw [integral_const_mul, integral_div, integral_id_unif hL]
    field_simp
  have hfin : ∫⁻ w, f w ∂(U L) ≠ ∞ := by
    refine ne_top_of_le_ne_top (b := ∫⁻ _, (1 : ℝ≥0∞) ∂(U L)) ?_ (lintegral_mono fun w => ?_)
    · simp
    · exact prob_le_one
  constructor
  · rw [measureReal_def, hP]
    refine ENNReal.toReal_le_of_le_ofReal (div_nonneg ha (by positivity)) ?_
    rw [← hgint]
    exact lintegral_mono hfg
  · intro hba
    rw [measureReal_def, hP]
    have ha' : 0 < a := hb.trans hba
    refine ENNReal.toReal_lt_of_lt_ofReal ?_
    rw [← hgint]
    refine lintegral_strict_mono_of_ae_le_of_ae_lt_on (s := Ioc (b * L / a) L)
      (ENNReal.measurable_ofReal.comp (by fun_prop)).aemeasurable hfin
      (Eventually.of_forall hfg) ?_ (Eventually.of_forall fun w hw => ?_)
    · have hlt : b * L / a < L := by
        rw [div_lt_iff₀ ha']
        nlinarith
      have hsub : Ioc (b * L / a) L ⊆ Icc 0 L := fun x hx =>
        ⟨le_trans (by positivity) hx.1.le, hx.2⟩
      rw [unif_apply measurableSet_Ioc, inter_eq_right.mpr hsub, Real.volume_Ioc]
      refine mul_ne_zero (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top) ?_
      simpa using hlt
    · have h1 : 1 < a * w / b / L := by
        rw [lt_div_iff₀ hL, one_mul, lt_div_iff₀ hb]
        have := hw.1
        rw [div_lt_iff₀ ha'] at this
        nlinarith
      calc f w ≤ 1 := prob_le_one
        _ < g w := by simpa [hg] using h1

private lemma prob_tie (hW : pdf.IsUniform W₀ (Icc 0 L) P) (hV : pdf.IsUniform V₀ (Icc 0 L) P)
    (hWV : IndepFun W₀ V₀ P) (hWm : Measurable W₀) (hVm : Measurable V₀)
    {a : ℝ} (ha : 0 < a) (b : ℝ) : P {ω | a * W₀ ω = b * V₀ ω} = 0 := by
  have hSm : MeasurableSet {q : ℝ × ℝ | a * q.1 = b * q.2} :=
    measurableSet_eq_fun (measurable_const.mul measurable_fst) (measurable_const.mul measurable_snd)
  have := measure_pair hW hV hWV hWm hVm hSm
  simp only [mem_ofPred_eq] at this
  rw [this, Measure.prod_apply_symm hSm]
  have hz : ∀ v : ℝ,
      (U L) ((fun x => (x, v)) ⁻¹' {q : ℝ × ℝ | a * q.1 = b * q.2}) = 0 := by
    intro v
    have : (fun x => (x, v)) ⁻¹' {q : ℝ × ℝ | a * q.1 = b * q.2} = {b * v / a} := by
      ext x
      simp only [mem_preimage, mem_ofPred_eq, mem_singleton_iff]
      rw [eq_div_iff ha.ne', mul_comm x a]
    rw [this, unif_singleton]
  simp only [hz, lintegral_zero]

private lemma prob_swap (hW : pdf.IsUniform W₀ (Icc 0 L) P) (hV : pdf.IsUniform V₀ (Icc 0 L) P)
    (hWV : IndepFun W₀ V₀ P) (hWm : Measurable W₀) (hVm : Measurable V₀) (a b : ℝ) :
    P {ω | a * V₀ ω < b * W₀ ω} = P {ω | a * W₀ ω < b * V₀ ω} := by
  have hS1 : MeasurableSet {q : ℝ × ℝ | a * q.2 < b * q.1} :=
    measurableSet_lt (measurable_const.mul measurable_snd) (measurable_const.mul measurable_fst)
  have hS2 : MeasurableSet {q : ℝ × ℝ | a * q.1 < b * q.2} :=
    measurableSet_lt (measurable_const.mul measurable_fst) (measurable_const.mul measurable_snd)
  have h1 := measure_pair hW hV hWV hWm hVm hS1
  have h2 := measure_pair hW hV hWV hWm hVm hS2
  simp only [mem_ofPred_eq] at h1 h2
  rw [h1, h2]
  have : {q : ℝ × ℝ | a * q.2 < b * q.1} = Prod.swap ⁻¹' {q : ℝ × ℝ | a * q.1 < b * q.2} := by
    ext q
    simp
  rw [this, ← Measure.map_apply measurable_swap hS2, Measure.prod_swap]

private lemma psi_add_le (hW : pdf.IsUniform W₀ (Icc 0 L) P) (hV : pdf.IsUniform V₀ (Icc 0 L) P)
    (hWV : IndepFun W₀ V₀ P) (hWm : Measurable W₀) (hVm : Measurable V₀) (a b : ℝ) :
    P.real {ω | b * V₀ ω < a * W₀ ω} + P.real {ω | a * V₀ ω < b * W₀ ω} ≤ 1 := by
  rw [measureReal_def, measureReal_def (s := {ω | a * V₀ ω < b * W₀ ω}),
    prob_swap hW hV hWV hWm hVm a b, ← measureReal_def, ← measureReal_def,
    ← measureReal_union]
  · exact measureReal_le_one
  · refine Set.disjoint_left.mpr fun ω h1 h2 => ?_
    simp only [mem_ofPred_eq] at h1 h2
    linarith
  · exact measurableSet_lt (measurable_const.mul hWm) (measurable_const.mul hVm)

private lemma psi_add_eq (hW : pdf.IsUniform W₀ (Icc 0 L) P) (hV : pdf.IsUniform V₀ (Icc 0 L) P)
    (hWV : IndepFun W₀ V₀ P) (hWm : Measurable W₀) (hVm : Measurable V₀)
    {a : ℝ} (ha : 0 < a) (b : ℝ) :
    P.real {ω | b * V₀ ω < a * W₀ ω} + P.real {ω | a * V₀ ω < b * W₀ ω} = 1 := by
  rw [measureReal_def, measureReal_def (s := {ω | a * V₀ ω < b * W₀ ω}),
    prob_swap hW hV hWV hWm hVm a b, ← measureReal_def, ← measureReal_def,
    ← measureReal_union]
  · have hT := prob_tie hW hV hWV hWm hVm ha b
    have hunion : {ω | b * V₀ ω < a * W₀ ω} ∪ {ω | a * W₀ ω < b * V₀ ω} =
        {ω | a * W₀ ω = b * V₀ ω}ᶜ := by
      ext ω
      simp only [mem_union, mem_ofPred_eq, mem_compl_iff]
      constructor
      · rintro (h | h) <;> intro h' <;> linarith
      · intro h
        rcases lt_or_gt_of_ne h with h | h
        · exact Or.inr h
        · exact Or.inl h
    have hTm : MeasurableSet {ω | a * W₀ ω = b * V₀ ω} :=
      measurableSet_eq_fun (measurable_const.mul hWm) (measurable_const.mul hVm)
    rw [hunion, probReal_compl_eq_one_sub hTm, measureReal_def, hT]
    simp
  · refine Set.disjoint_left.mpr fun ω h1 h2 => ?_
    simp only [mem_ofPred_eq] at h1 h2
    linarith
  · exact measurableSet_lt (measurable_const.mul hWm) (measurable_const.mul hVm)

private lemma psi_self (hW : pdf.IsUniform W₀ (Icc 0 L) P) (hV : pdf.IsUniform V₀ (Icc 0 L) P)
    (hWV : IndepFun W₀ V₀ P) (hWm : Measurable W₀) (hVm : Measurable V₀)
    {a : ℝ} (ha : 0 < a) : P.real {ω | a * V₀ ω < a * W₀ ω} = 1 / 2 := by
  have := psi_add_eq hW hV hWV hWm hVm ha a
  linarith

private lemma psi_le (hW : pdf.IsUniform W₀ (Icc 0 L) P) (hV : pdf.IsUniform V₀ (Icc 0 L) P)
    (hWV : IndepFun W₀ V₀ P) (hWm : Measurable W₀) (hVm : Measurable V₀) (hL : 0 < L)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    P.real {ω | V₀ ω * b < W₀ ω * a} ≤ a / b / 2 ∧
      (b < a → P.real {ω | V₀ ω * b < W₀ ω * a} < a / b / 2) := by
  have hset : {ω | V₀ ω * b < W₀ ω * a} = {ω | b * V₀ ω < a * W₀ ω} := by
    ext ω
    simp only [mem_ofPred_eq, mul_comm]
  rw [hset, div_div, mul_comm b 2]
  exact prob_lt_le hW hV hWV hWm hVm hL ha hb

private lemma psi_add_le' (hW : pdf.IsUniform W₀ (Icc 0 L) P) (hV : pdf.IsUniform V₀ (Icc 0 L) P)
    (hWV : IndepFun W₀ V₀ P) (hWm : Measurable W₀) (hVm : Measurable V₀) (a b : ℝ) :
    P.real {ω | V₀ ω * b < W₀ ω * a} + P.real {ω | V₀ ω * a < W₀ ω * b} ≤ 1 := by
  have h1 : {ω | V₀ ω * b < W₀ ω * a} = {ω | b * V₀ ω < a * W₀ ω} := by
    ext ω
    simp only [mem_ofPred_eq, mul_comm]
  have h2 : {ω | V₀ ω * a < W₀ ω * b} = {ω | a * V₀ ω < b * W₀ ω} := by
    ext ω
    simp only [mem_ofPred_eq, mul_comm]
  rw [h1, h2]
  exact psi_add_le hW hV hWV hWm hVm a b

private lemma psi_add_eq' (hW : pdf.IsUniform W₀ (Icc 0 L) P) (hV : pdf.IsUniform V₀ (Icc 0 L) P)
    (hWV : IndepFun W₀ V₀ P) (hWm : Measurable W₀) (hVm : Measurable V₀) {a : ℝ} (ha : 0 < a)
    (b : ℝ) : P.real {ω | V₀ ω * b < W₀ ω * a} + P.real {ω | V₀ ω * a < W₀ ω * b} = 1 := by
  have h1 : {ω | V₀ ω * b < W₀ ω * a} = {ω | b * V₀ ω < a * W₀ ω} := by
    ext ω
    simp only [mem_ofPred_eq, mul_comm]
  have h2 : {ω | V₀ ω * a < W₀ ω * b} = {ω | a * V₀ ω < b * W₀ ω} := by
    ext ω
    simp only [mem_ofPred_eq, mul_comm]
  rw [h1, h2]
  exact psi_add_eq hW hV hWV hWm hVm ha b

private lemma psi_self' (hW : pdf.IsUniform W₀ (Icc 0 L) P) (hV : pdf.IsUniform V₀ (Icc 0 L) P)
    (hWV : IndepFun W₀ V₀ P) (hWm : Measurable W₀) (hVm : Measurable V₀) {a : ℝ} (ha : 0 < a) :
    P.real {ω | V₀ ω * a < W₀ ω * a} = 1 / 2 := by
  have := psi_add_eq' hW hV hWV hWm hVm ha a
  linarith

end FairRandomization

/-! ### The competitive game -/

section Competition

open Finset

variable {k : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- **Competitive payoff of two bet-hedging lineages.** For a probability measure `P`, an
environment sequence `X` and initial sizes `W₀` and `V₀`, the payoff
`M_n(f, g) = P(V₀ W_n(g) < W₀ W_n(f))` is the probability that, after `n` generations of the same
environments, the lineage with strategy `f` and initial size `W₀` outnumbers the lineage with
strategy `g` and initial size `V₀`, where `W_n` is the lineage size.

Source: O. Tal and T. D. Tran, "Adaptive bet-hedging revisited: considerations of risk and time
horizon", Bulletin of Mathematical Biology 82 (2020), Article 50, Appendix I (Proposition 3). -/
noncomputable def competitivePayoff (P : Measure Ω) (o : Matrix (Fin k) (Fin k) ℝ)
    (X : ℕ → Ω → Fin k) (W₀ V₀ : Ω → ℝ) (n : ℕ) (f g : Fin k → ℝ) : ℝ :=
  P.real {ω | V₀ ω * lineageSize o g (X · ω) n < W₀ ω * lineageSize o f (X · ω) n}

/-- **Competitive bet-hedging game between two lineages.** In the two-environment model, each of
two lineages chooses the probability `f ∈ [0, 1]` of phenotype `0`, that is the strategy
`![f, 1 - f]`, and receives its competitive payoff against the other at horizon `n`: player `0`
receives `M_n(σ 0, σ 1)` and player `1` receives `M_n(σ 1, σ 0)`, where `M_n` is the competitive
payoff.

Source: O. Tal and T. D. Tran, "Adaptive bet-hedging revisited: considerations of risk and time
horizon", Bulletin of Mathematical Biology 82 (2020), Article 50, Appendix I. -/
noncomputable def competitiveGame (P : Measure Ω) (o : Matrix (Fin 2) (Fin 2) ℝ)
    (X : ℕ → Ω → Fin 2) (W₀ V₀ : Ω → ℝ) (n : ℕ) :
    MathlibExt.GameTheory.StrategicGame (Fin 2) (fun _ => Set.Icc (0 : ℝ) 1) where
  payoff i σ :=
    ![competitivePayoff P o X W₀ V₀ n ![(σ 0 : ℝ), 1 - σ 0] ![(σ 1 : ℝ), 1 - σ 1],
      competitivePayoff P o X W₀ V₀ n ![(σ 1 : ℝ), 1 - σ 1] ![(σ 0 : ℝ), 1 - σ 0]] i
  strategy_nonempty _ := ⟨⟨0, le_rfl, zero_le_one⟩⟩

theorem competitiveGame_isNash_iff (P : Measure Ω) (o : Matrix (Fin 2) (Fin 2) ℝ)
    (X : ℕ → Ω → Fin 2) (W₀ V₀ : Ω → ℝ) (n : ℕ) (σ : Fin 2 → Set.Icc (0 : ℝ) 1) :
    (competitiveGame P o X W₀ V₀ n).IsNash σ ↔
      (∀ f ∈ Set.Icc (0 : ℝ) 1,
        competitivePayoff P o X W₀ V₀ n ![f, 1 - f] ![(σ 1 : ℝ), 1 - σ 1] ≤
          competitivePayoff P o X W₀ V₀ n ![(σ 0 : ℝ), 1 - σ 0] ![(σ 1 : ℝ), 1 - σ 1]) ∧
      (∀ g ∈ Set.Icc (0 : ℝ) 1,
        competitivePayoff P o X W₀ V₀ n ![g, 1 - g] ![(σ 0 : ℝ), 1 - σ 0] ≤
          competitivePayoff P o X W₀ V₀ n ![(σ 1 : ℝ), 1 - σ 1] ![(σ 0 : ℝ), 1 - σ 0]) := by
  simp only [MathlibExt.GameTheory.StrategicGame.IsNash,
    MathlibExt.GameTheory.StrategicGame.IsBestResponse, Fin.forall_fin_two, competitiveGame,
    Function.update_self, Function.update_eq_self, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  simp only [ne_eq, zero_ne_one, not_false_eq_true, Function.update_of_ne, one_ne_zero,
    Subtype.forall]

variable {P : Measure Ω} [IsProbabilityMeasure P]

-- The lineage size as a product over the first `n` generations.
private lemma lineageSize_eq_fin (o : Matrix (Fin k) (Fin k) ℝ) (f : Fin k → ℝ)
    (x : ℕ → Fin k) (n : ℕ) : lineageSize o f x n = ∏ t : Fin n, (o *ᵥ f) (x t) := by
  unfold lineageSize
  rw [Fin.prod_univ_eq_prod_range (fun t => (o *ᵥ f) (x t)) n]

omit [IsProbabilityMeasure P] in
private lemma prob_path {X : ℕ → Ω → Fin k} (hind : iIndepFun X P) (n : ℕ)
    (x : Fin n → Fin k) :
    P.real {ω | ∀ t : Fin n, X t ω = x t} = ∏ t : Fin n, P.real {ω | X t ω = x t} := by
  have hind' : iIndepFun (fun t : Fin n => X t) P := hind.precomp Fin.val_injective
  have h := hind'.measure_inter_preimage_eq_mul univ (sets := fun t => {x t})
    (fun t _ => measurableSet_singleton _)
  have hset : {ω | ∀ t : Fin n, X t ω = x t} =
      ⋂ t ∈ (univ : Finset (Fin n)), (fun t : Fin n => X t) t ⁻¹' {x t} := by
    ext ω
    simp
  rw [measureReal_def, hset, h, ENNReal.toReal_prod]
  rfl

-- The payoff is an average over the environment paths of the probability that one fairly
-- randomized initial size beats the other.
private lemma payoff_eq_sum {X : ℕ → Ω → Fin k} (hX : ∀ t, Measurable (X t))
    {W₀ V₀ : Ω → ℝ} (hWm : Measurable W₀) (hVm : Measurable V₀)
    (hWVX : IndepFun (fun ω => (W₀ ω, V₀ ω)) (fun ω t => X t ω) P)
    (o : Matrix (Fin k) (Fin k) ℝ) (n : ℕ) (f g : Fin k → ℝ) :
    competitivePayoff P o X W₀ V₀ n f g = ∑ x : Fin n → Fin k,
      P.real {ω | ∀ t : Fin n, X t ω = x t} *
        P.real {ω | V₀ ω * ∏ t, (o *ᵥ g) (x t) < W₀ ω * ∏ t, (o *ᵥ f) (x t)} := by
  set E : Ω → (Fin n → Fin k) := fun ω t => X t ω with hE_def
  have hE : Measurable E := measurable_pi_iff.mpr (fun t => hX t)
  have hpair : Measurable fun ω => (W₀ ω, V₀ ω) := hWm.prodMk hVm
  have hind : IndepFun E (fun ω => (W₀ ω, V₀ ω)) P := by
    have hr : Measurable (fun e : ℕ → Fin k => fun t : Fin n => e t) :=
      measurable_pi_iff.mpr (fun t => measurable_pi_apply _)
    exact (hWVX.comp measurable_id hr).symm
  set S : (Fin n → Fin k) → Set (ℝ × ℝ) := fun x =>
    {q | q.2 * ∏ t, (o *ᵥ g) (x t) < q.1 * ∏ t, (o *ᵥ f) (x t)} with hS_def
  have hSm : ∀ x, MeasurableSet (S x) := fun x =>
    measurableSet_lt (measurable_snd.mul measurable_const) (measurable_fst.mul measurable_const)
  have hA : {ω | V₀ ω * lineageSize o g (X · ω) n < W₀ ω * lineageSize o f (X · ω) n} =
      ⋃ x ∈ (univ : Finset (Fin n → Fin k)),
        (E ⁻¹' {x} ∩ (fun ω => (W₀ ω, V₀ ω)) ⁻¹' S x) := by
    ext ω
    simp only [lineageSize_eq_fin, Set.mem_ofPred_eq, mem_univ, Set.iUnion_true,
      Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, hS_def, hE_def]
    constructor
    · intro h
      exact ⟨fun t => X t ω, rfl, h⟩
    · rintro ⟨x, hx, h⟩
      subst hx
      exact h
  rw [competitivePayoff, hA, measureReal_biUnion_finset]
  · refine Finset.sum_congr rfl fun x _ => ?_
    have h := hind.measure_inter_preimage_eq_mul {x} (S x) (measurableSet_singleton x) (hSm x)
    rw [measureReal_def, h, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def]
    congr 1
    congr 1
    ext ω
    simp [hE_def, funext_iff]
  · intro x _ y _ hxy
    refine Set.disjoint_left.mpr fun ω h1 h2 => hxy ?_
    exact (Set.mem_singleton_iff.mp h1.1).symm.trans (Set.mem_singleton_iff.mp h2.1)
  · exact fun x _ => (hE (measurableSet_singleton x)).inter (hpair (hSm x))

end Competition

/-! ### Two environments: the competitive equilibrium -/

section CompetitionTwo

open Finset

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private lemma fin_two_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> simp

-- The probability `P(X_t = i)` when `P(X_t = 0) = q t`.
private noncomputable def envWeight (q : ℕ → ℝ) (t : ℕ) (i : Fin 2) : ℝ :=
  if i = 0 then q t else 1 - q t

-- The probability of an environment path of length `n`.
private noncomputable def pathWeight (q : ℕ → ℝ) {n : ℕ} (x : Fin n → Fin 2) : ℝ :=
  ∏ t : Fin n, envWeight q t (x t)

-- The lineage size along an environment path of length `n`.
private noncomputable def pathSize (o : Matrix (Fin 2) (Fin 2) ℝ) (f : ℝ) {n : ℕ}
    (x : Fin n → Fin 2) : ℝ :=
  ∏ t : Fin n, (o *ᵥ ![f, 1 - f]) (x t)

private lemma prob_env {X : ℕ → Ω → Fin 2} (hX : ∀ t, Measurable (X t)) {q : ℕ → ℝ}
    (hq : ∀ t, P.real {ω | X t ω = 0} = q t) (t : ℕ) (i : Fin 2) :
    P.real {ω | X t ω = i} = envWeight q t i := by
  rcases fin_two_cases i with rfl | rfl
  · simp [envWeight, hq]
  · have hset : {ω | X t ω = 1} = {ω | X t ω = 0}ᶜ := by
      ext ω
      rcases fin_two_cases (X t ω) with h | h <;> simp [h]
    have hm : MeasurableSet {ω | X t ω = 0} := (hX t) (measurableSet_singleton 0)
    rw [hset, probReal_compl_eq_one_sub hm, hq]
    simp [envWeight]

private lemma sum_pathWeight_mul_prod (q : ℕ → ℝ) (n : ℕ) (h : Fin 2 → ℝ) :
    ∑ x : Fin n → Fin 2, pathWeight q x * ∏ t, h (x t) =
      ∏ t : Fin n, (q t * h 0 + (1 - q t) * h 1) := by
  simp only [pathWeight, ← Finset.prod_mul_distrib]
  rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum (fun _ : Fin n => (univ : Finset (Fin 2)))
    (fun (t : Fin n) (i : Fin 2) => envWeight q t i * h i)]
  refine Finset.prod_congr rfl fun t _ => ?_
  simp [Fin.sum_univ_two, envWeight]

private lemma sum_pathWeight (q : ℕ → ℝ) (n : ℕ) :
    ∑ x : Fin n → Fin 2, pathWeight q x = 1 := by
  have := sum_pathWeight_mul_prod q n (fun _ => 1)
  simp only [Finset.prod_const_one, mul_one] at this
  simpa using this

private lemma pathWeight_nonneg {q : ℕ → ℝ} (hq01 : ∀ t, 0 ≤ q t ∧ q t ≤ 1) {n : ℕ}
    (x : Fin n → Fin 2) : 0 ≤ pathWeight q x := by
  refine Finset.prod_nonneg fun t _ => ?_
  unfold envWeight
  split_ifs
  · exact (hq01 t).1
  · linarith [(hq01 t).2]

private lemma envWeight_pos_of_pathWeight_pos {q : ℕ → ℝ} (hq01 : ∀ t, 0 ≤ q t ∧ q t ≤ 1)
    {n : ℕ} {x : Fin n → Fin 2} (hx : 0 < pathWeight q x) (t : Fin n) :
    0 < envWeight q t (x t) := by
  have hne := (Finset.prod_ne_zero_iff.mp hx.ne') t (mem_univ t)
  have hnn : 0 ≤ envWeight q t (x t) := by
    unfold envWeight
    split_ifs
    · exact (hq01 t).1
    · linarith [(hq01 t).2]
  exact lt_of_le_of_ne hnn (Ne.symm hne)

-- AM–GM: nonnegative numbers with mean at most `1` have product at most `1`, with equality only
-- when they all equal `1`.
private lemma prod_le_one_of_mean {n : ℕ} (hn : 0 < n) {S : Fin n → ℝ} (hS : ∀ t, 0 ≤ S t)
    (hmean : ∑ t, (1 / (n : ℝ)) * S t ≤ 1) :
    ∏ t, S t ≤ 1 ∧ (∏ t, S t = 1 → ∀ t, S t = 1) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hw : ∑ _t : Fin n, (1 / (n : ℝ)) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hamgm := Real.geom_mean_le_arith_mean_weighted univ (fun _ => 1 / (n : ℝ)) S
    (fun _ _ => by positivity) hw (fun t _ => hS t)
  rw [Real.finsetProd_rpow _ _ (fun t _ => hS t)] at hamgm
  have hP : 0 ≤ ∏ t, S t := Finset.prod_nonneg fun t _ => hS t
  have hle : ∏ t, S t ≤ 1 := by
    by_contra h
    push Not at h
    have : 1 < (∏ t, S t) ^ (1 / (n : ℝ)) := Real.one_lt_rpow h (by positivity)
    linarith
  refine ⟨hle, fun heq t => ?_⟩
  have hone : (∏ t, S t) ^ (1 / (n : ℝ)) = 1 := by rw [heq, Real.one_rpow]
  have hmean1 : ∑ t, (1 / (n : ℝ)) * S t = 1 := le_antisymm hmean ((le_of_eq hone.symm).trans hamgm)
  have heqmean : ∏ t, S t ^ (1 / (n : ℝ)) = ∑ t, (1 / (n : ℝ)) * S t := by
    rw [Real.finsetProd_rpow _ _ (fun t _ => hS t), hone, hmean1]
  have hall := (Real.geom_mean_eq_arith_mean_weighted_iff_of_pos univ (fun _ => 1 / (n : ℝ)) S
    (fun _ _ => by positivity) hw (fun t _ => hS t)).mp heqmean
  have hconst : ∑ s, (1 / (n : ℝ)) * S s = S t := by
    rw [Finset.sum_congr rfl fun s _ => by rw [hall s (mem_univ s) t (mem_univ t)],
      ← Finset.sum_mul,
      hw, one_mul]
  rw [← hconst, hmean1]

private lemma mean_nonneg {q : ℕ → ℝ} (hq01 : ∀ t, 0 ≤ q t ∧ q t ≤ 1) (n : ℕ) :
    0 ≤ (∑ t ∈ range n, q t) / n :=
  div_nonneg (Finset.sum_nonneg fun t _ => (hq01 t).1) (Nat.cast_nonneg n)

private lemma mean_le_one {q : ℕ → ℝ} (hq01 : ∀ t, 0 ≤ q t ∧ q t ≤ 1) {n : ℕ} (hn : 0 < n) :
    (∑ t ∈ range n, q t) / n ≤ 1 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [div_le_one hn']
  calc ∑ t ∈ range n, q t ≤ ∑ _t ∈ range n, (1 : ℝ) := Finset.sum_le_sum fun t _ => (hq01 t).2
    _ = n := by simp

private lemma mean_pos {q : ℕ → ℝ} (hq01 : ∀ t, 0 ≤ q t ∧ q t ≤ 1) {n t : ℕ} (ht : t < n)
    (hqt : 0 < q t) : 0 < (∑ t ∈ range n, q t) / n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_lt_of_lt ht)
  refine div_pos ?_ hn'
  exact lt_of_lt_of_le hqt (Finset.single_le_sum (fun s _ => (hq01 s).1) (mem_range.mpr ht))

private lemma mean_lt_one {q : ℕ → ℝ} (hq01 : ∀ t, 0 ≤ q t ∧ q t ≤ 1) {n t : ℕ} (ht : t < n)
    (hqt : q t < 1) : (∑ t ∈ range n, q t) / n < 1 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_lt_of_lt ht)
  rw [div_lt_one hn']
  have h1 : 0 < ∑ s ∈ range n, (1 - q s) :=
    lt_of_lt_of_le (sub_pos.mpr hqt)
      (Finset.single_le_sum (f := fun s => 1 - q s) (fun s _ => by linarith [(hq01 s).2])
        (mem_range.mpr ht))
  rw [Finset.sum_sub_distrib] at h1
  simpa using h1

/-- Let `P` be a probability measure on the measurable space `Ω`, and let `X t : Ω → Fin 2` be
measurable for every `t` and jointly independent under `P`. If `P.real {ω | X t ω = 0} = q t` for
every `t`, then for any `x : Fin n → Fin 2`, the probability that the first `n` environments follow
`x` is `pathWeight q x`. -/
private lemma prob_path_eq_pathWeight {X : ℕ → Ω → Fin 2} (hX : ∀ t, Measurable (X t))
    (hind : iIndepFun X P) {q : ℕ → ℝ} (hq : ∀ t, P.real {ω | X t ω = 0} = q t) {n : ℕ}
    (x : Fin n → Fin 2) : P.real {ω | ∀ t : Fin n, X t ω = x t} = pathWeight q x := by
  rw [prob_path hind]
  exact Finset.prod_congr rfl fun t _ => prob_env hX hq t (x t)

private lemma payoff_eq_pathSum {o : Matrix (Fin 2) (Fin 2) ℝ} {X : ℕ → Ω → Fin 2}
    (hX : ∀ t, Measurable (X t)) (hind : iIndepFun X P) {q : ℕ → ℝ}
    (hq : ∀ t, P.real {ω | X t ω = 0} = q t) {W₀ V₀ : Ω → ℝ} (hWm : Measurable W₀)
    (hVm : Measurable V₀) (hWVX : IndepFun (fun ω => (W₀ ω, V₀ ω)) (fun ω t => X t ω) P)
    (n : ℕ) (f g : ℝ) :
    competitivePayoff P o X W₀ V₀ n ![f, 1 - f] ![g, 1 - g] =
      ∑ x : Fin n → Fin 2, pathWeight q x *
        P.real {ω | V₀ ω * pathSize o g x < W₀ ω * pathSize o f x} := by
  rw [payoff_eq_sum hX hWm hVm hWVX]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [prob_path_eq_pathWeight hX hind hq x]
  rfl

-- The payoffs of two strategies against each other sum to at most `1`.
private lemma payoff_add_le {o : Matrix (Fin 2) (Fin 2) ℝ} {X : ℕ → Ω → Fin 2}
    (hX : ∀ t, Measurable (X t)) (hind : iIndepFun X P) {q : ℕ → ℝ}
    (hq : ∀ t, P.real {ω | X t ω = 0} = q t) {W₀ V₀ : Ω → ℝ} {L : ℝ}
    (hW : pdf.IsUniform W₀ (Set.Icc 0 L) P) (hV : pdf.IsUniform V₀ (Set.Icc 0 L) P)
    (hWm : Measurable W₀) (hVm : Measurable V₀) (hWV : IndepFun W₀ V₀ P)
    (hWVX : IndepFun (fun ω => (W₀ ω, V₀ ω)) (fun ω t => X t ω) P) (n : ℕ) (f g : ℝ) :
    competitivePayoff P o X W₀ V₀ n ![f, 1 - f] ![g, 1 - g] +
      competitivePayoff P o X W₀ V₀ n ![g, 1 - g] ![f, 1 - f] ≤ 1 := by
  have hq01 : ∀ t, 0 ≤ q t ∧ q t ≤ 1 := fun t =>
    ⟨hq t ▸ measureReal_nonneg, hq t ▸ measureReal_le_one⟩
  have hπ0 := pathWeight_nonneg hq01 (n := n)
  rw [payoff_eq_pathSum hX hind hq hWm hVm hWVX, payoff_eq_pathSum hX hind hq hWm hVm hWVX,
    ← Finset.sum_add_distrib]
  calc ∑ x : Fin n → Fin 2, (pathWeight q x *
        P.real {ω | V₀ ω * pathSize o g x < W₀ ω * pathSize o f x} +
        pathWeight q x * P.real {ω | V₀ ω * pathSize o f x < W₀ ω * pathSize o g x})
      ≤ ∑ x : Fin n → Fin 2, pathWeight q x := by
        refine Finset.sum_le_sum fun x _ => ?_
        rw [← mul_add]
        exact mul_le_of_le_one_right (hπ0 x) (psi_add_le' hW hV hWV hWm hVm _ _)
    _ = 1 := sum_pathWeight q n

-- The competitive game for independent environments, with `P(X_t = 0) = q t`: against the
-- Kelly fraction `f*` of the mean `q̄` over the horizon, every other strategy has payoff below
-- `1 / 2`, and the payoffs of two strategies sum to at most `1`.
private lemma competition_core {o : Matrix (Fin 2) (Fin 2) ℝ} (ho : ∀ i j, 0 ≤ o i j)
    (h0 : o 0 1 < o 0 0) (h1 : o 1 0 < o 1 1) {X : ℕ → Ω → Fin 2} (hX : ∀ t, Measurable (X t))
    (hind : iIndepFun X P) {q : ℕ → ℝ} (hq : ∀ t, P.real {ω | X t ω = 0} = q t)
    {W₀ V₀ : Ω → ℝ} {L : ℝ} (hL : 0 < L) (hW : pdf.IsUniform W₀ (Set.Icc 0 L) P)
    (hV : pdf.IsUniform V₀ (Set.Icc 0 L) P) (hWm : Measurable W₀) (hVm : Measurable V₀)
    (hWV : IndepFun W₀ V₀ P) (hWVX : IndepFun (fun ω => (W₀ ω, V₀ ω)) (fun ω t => X t ω) P)
    {n : ℕ} (hn : 0 < n) (fK : ℝ) (hfK : fK = kellyFraction o ((∑ t ∈ range n, q t) / n)) :
    competitivePayoff P o X W₀ V₀ n ![fK, 1 - fK] ![fK, 1 - fK] = 1 / 2 ∧
      (∀ f ∈ Set.Icc (0 : ℝ) 1, f ≠ fK →
        competitivePayoff P o X W₀ V₀ n ![f, 1 - f] ![fK, 1 - fK] < 1 / 2) ∧
      (∀ f g : ℝ, competitivePayoff P o X W₀ V₀ n ![f, 1 - f] ![g, 1 - g] +
        competitivePayoff P o X W₀ V₀ n ![g, 1 - g] ![f, 1 - f] ≤ 1) ∧
      (∀ g : ℝ, competitivePayoff P o X W₀ V₀ n ![fK, 1 - fK] ![g, 1 - g] +
        competitivePayoff P o X W₀ V₀ n ![g, 1 - g] ![fK, 1 - fK] = 1) := by
  have hq01 : ∀ t, 0 ≤ q t ∧ q t ≤ 1 := fun t =>
    ⟨hq t ▸ measureReal_nonneg, hq t ▸ measureReal_le_one⟩
  set qb := (∑ t ∈ range n, q t) / n with hqb
  have hqb0 : 0 ≤ qb := mean_nonneg hq01 n
  have hqb1 : qb ≤ 1 := mean_le_one hq01 hn
  have hfK01 : 0 ≤ fK ∧ fK ≤ 1 := hfK ▸ kellyFraction_mem_Icc o qb
  -- the payoff as an average over environment paths
  have hM := payoff_eq_pathSum (o := o) hX hind hq hWm hVm hWVX n
  -- the Kelly lineage has positive size on every path of positive probability
  have hc0 : (∃ t : Fin n, 0 < q t) → 0 < (o *ᵥ ![fK, 1 - fK]) 0 := by
    rintro ⟨t, ht⟩
    rw [hfK]
    exact mulVec_kellyFraction_zero_pos ho h0 h1 (mean_pos hq01 t.isLt ht)
  have hc1 : (∃ t : Fin n, q t < 1) → 0 < (o *ᵥ ![fK, 1 - fK]) 1 := by
    rintro ⟨t, ht⟩
    rw [hfK]
    exact mulVec_kellyFraction_one_pos ho h0 h1 (mean_lt_one hq01 t.isLt ht)
  have hKpos : ∀ x : Fin n → Fin 2, 0 < pathWeight q x → 0 < pathSize o fK x := by
    intro x hx
    refine Finset.prod_pos fun t _ => ?_
    have hw := envWeight_pos_of_pathWeight_pos hq01 hx t
    rcases fin_two_cases (x t) with hxt | hxt
    · rw [hxt] at hw ⊢
      simp only [envWeight, ite_true] at hw
      exact hc0 ⟨t, hw⟩
    · rw [hxt] at hw ⊢
      simp only [envWeight, one_ne_zero, ite_false, sub_pos] at hw
      exact hc1 ⟨t, hw⟩
  have hπ0 := pathWeight_nonneg hq01 (n := n)
  -- payoffs of `f*` against itself
  have hself : competitivePayoff P o X W₀ V₀ n ![fK, 1 - fK] ![fK, 1 - fK] = 1 / 2 := by
    rw [hM]
    calc ∑ x : Fin n → Fin 2, pathWeight q x *
          P.real {ω | V₀ ω * pathSize o fK x < W₀ ω * pathSize o fK x}
        = ∑ x : Fin n → Fin 2, pathWeight q x * (1 / 2) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rcases (hπ0 x).lt_or_eq with hx | hx
          · rw [psi_self' hW hV hWV hWm hVm (hKpos x hx)]
          · rw [← hx, zero_mul, zero_mul]
      _ = 1 / 2 := by rw [← Finset.sum_mul, sum_pathWeight, one_mul]
  -- the sum of the two payoffs
  have hsum := payoff_add_le (o := o) hX hind hq hW hV hWm hVm hWV hWVX n
  have hsumK : ∀ g : ℝ, competitivePayoff P o X W₀ V₀ n ![fK, 1 - fK] ![g, 1 - g] +
      competitivePayoff P o X W₀ V₀ n ![g, 1 - g] ![fK, 1 - fK] = 1 := by
    intro g
    rw [hM, hM, ← Finset.sum_add_distrib]
    calc ∑ x : Fin n → Fin 2, (pathWeight q x *
          P.real {ω | V₀ ω * pathSize o g x < W₀ ω * pathSize o fK x} +
          pathWeight q x * P.real {ω | V₀ ω * pathSize o fK x < W₀ ω * pathSize o g x})
        = ∑ x : Fin n → Fin 2, pathWeight q x := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [← mul_add]
          rcases (hπ0 x).lt_or_eq with hx | hx
          · rw [psi_add_eq' hW hV hWV hWm hVm (hKpos x hx), mul_one]
          · rw [← hx, zero_mul]
      _ = 1 := sum_pathWeight q n
  refine ⟨hself, ?_, hsum, hsumK⟩
  -- the strict bound against `f*`
  intro f hf hne
  set α : Fin 2 → ℝ := fun i => (o *ᵥ ![f, 1 - f]) i / (o *ᵥ ![fK, 1 - fK]) i with hα
  have hα0 : ∀ i, 0 ≤ α i := fun i =>
    div_nonneg (mulVec_two_nonneg ho hf.1 hf.2 i) (mulVec_two_nonneg ho hfK01.1 hfK01.2 i)
  set R : (Fin n → Fin 2) → ℝ := fun x => pathSize o f x / pathSize o fK x with hR
  have hRprod : ∀ x, R x = ∏ t, α (x t) := fun x => by
    simp only [hR, hα, pathSize, Finset.prod_div_distrib]
  set S : Fin n → ℝ := fun t => q t * α 0 + (1 - q t) * α 1 with hS
  have hS0 : ∀ t, 0 ≤ S t := fun t =>
    add_nonneg (mul_nonneg (hq01 t).1 (hα0 0)) (mul_nonneg (by linarith [(hq01 t).2]) (hα0 1))
  have hER : ∑ x, pathWeight q x * R x = ∏ t, S t := by
    simp only [hRprod]
    exact sum_pathWeight_mul_prod q n α
  have hmean : ∑ t, (1 / (n : ℝ)) * S t ≤ 1 := by
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    have hsumS : ∑ t, (1 / (n : ℝ)) * S t = qb * α 0 + (1 - qb) * α 1 := by
      simp only [hS, hqb, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul,
        Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, Fin.sum_univ_eq_sum_range (fun t => q t) n]
      field_simp
    rw [hsumS]
    have := kellyFraction_ratio_le ho h0 h1 hqb0 hqb1 hf.1 hf.2
    rw [← hfK] at this
    exact this
  obtain ⟨hprod_le, hprod_eq⟩ := prod_le_one_of_mean hn hS0 hmean
  -- termwise comparison with the expected ratio
  have hterm : ∀ x, pathWeight q x *
      P.real {ω | V₀ ω * pathSize o fK x < W₀ ω * pathSize o f x} ≤
        pathWeight q x * (R x / 2) := by
    intro x
    rcases (hπ0 x).lt_or_eq with hx | hx
    · exact mul_le_mul_of_nonneg_left
        (psi_le hW hV hWV hWm hVm hL (Finset.prod_nonneg fun t _ =>
          mulVec_two_nonneg ho hf.1 hf.2 _) (hKpos x hx)).1 (hπ0 x)
    · rw [← hx, zero_mul, zero_mul]
  have hle : competitivePayoff P o X W₀ V₀ n ![f, 1 - f] ![fK, 1 - fK] ≤ (∏ t, S t) / 2 := by
    rw [hM, ← hER, Finset.sum_div]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [mul_div_assoc]
    exact hterm x
  by_contra hge
  push Not at hge
  have hprod1 : ∏ t, S t = 1 := le_antisymm hprod_le (by linarith)
  have hall1 := hprod_eq hprod1
  -- every term of the comparison is tight
  have htight : ∀ x, pathWeight q x * (R x / 2) -
      pathWeight q x * P.real {ω | V₀ ω * pathSize o fK x < W₀ ω * pathSize o f x} = 0 := by
    have hzero : ∑ x, (pathWeight q x * (R x / 2) -
        pathWeight q x * P.real {ω | V₀ ω * pathSize o fK x < W₀ ω * pathSize o f x}) = 0 := by
      rw [Finset.sum_sub_distrib, ← hM]
      have : ∑ x, pathWeight q x * (R x / 2) = (∏ t, S t) / 2 := by
        rw [← hER, Finset.sum_div]
        exact Finset.sum_congr rfl fun x _ => by ring
      rw [this, hprod1]
      linarith
    intro x
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => sub_nonneg.mpr (hterm x))).mp hzero x
      (mem_univ x)
  have hRle : ∀ x, 0 < pathWeight q x → R x ≤ 1 := by
    intro x hx
    by_contra hR1
    push Not at hR1
    have hlt : pathSize o fK x < pathSize o f x := by
      have := (one_lt_div (hKpos x hx)).mp hR1
      exact this
    have hstrict := (psi_le hW hV hWV hWm hVm hL (Finset.prod_nonneg fun t _ =>
      mulVec_two_nonneg ho hf.1 hf.2 _) (hKpos x hx)).2 hlt
    have := htight x
    have : pathWeight q x * P.real {ω | V₀ ω * pathSize o fK x < W₀ ω * pathSize o f x} <
        pathWeight q x * (R x / 2) := mul_lt_mul_of_pos_left hstrict hx
    linarith
  have hR1 : ∀ x, 0 < pathWeight q x → R x = 1 := by
    have hzero : ∑ x, pathWeight q x * (1 - R x) = 0 := by
      simp only [mul_sub, mul_one, Finset.sum_sub_distrib, sum_pathWeight, hER, hprod1, sub_self]
    intro x hx
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => ?_)).mp hzero x (mem_univ x)
    · rcases mul_eq_zero.mp this with h | h
      · exact absurd h hx.ne'
      · linarith
    · rcases (hπ0 y).lt_or_eq with hy | hy
      · exact mul_nonneg (hπ0 y) (sub_nonneg.mpr (hRle y hy))
      · rw [← hy, zero_mul]
  apply hne
  by_cases hA : ∃ t₀ : Fin n, 0 < q t₀ ∧ q t₀ < 1
  · obtain ⟨t₀, hqt₀, hqt₀'⟩ := hA
    set x₀ : Fin n → Fin 2 := fun t => if 0 < q t then 0 else 1 with hx₀
    set x₁ : Fin n → Fin 2 := Function.update x₀ t₀ 1 with hx₁
    have hpos₀ : 0 < pathWeight q x₀ := by
      refine Finset.prod_pos fun t _ => ?_
      by_cases ht : 0 < q t
      · simp [hx₀, ht, envWeight]
      · have : q t = 0 := le_antisymm (not_lt.mp ht) (hq01 t).1
        simp [hx₀, envWeight, this]
    have hpos₁ : 0 < pathWeight q x₁ := by
      refine Finset.prod_pos fun t _ => ?_
      by_cases ht : t = t₀
      · subst ht
        simp [hx₁, envWeight, hqt₀']
      · rw [hx₁, Function.update_of_ne ht]
        by_cases ht' : 0 < q t
        · simp [hx₀, ht', envWeight]
        · have : q t = 0 := le_antisymm (not_lt.mp ht') (hq01 t).1
          simp [hx₀, envWeight, this]
    have hR₀ := hR1 x₀ hpos₀
    have hR₁ := hR1 x₁ hpos₁
    rw [hRprod, ← Finset.mul_prod_erase univ _ (mem_univ t₀)] at hR₀ hR₁
    have hx₀t₀ : x₀ t₀ = 0 := by simp [hx₀, hqt₀]
    have hx₁t₀ : x₁ t₀ = 1 := by simp [hx₁]
    have herase : ∏ t ∈ univ.erase t₀, α (x₁ t) = ∏ t ∈ univ.erase t₀, α (x₀ t) :=
      Finset.prod_congr rfl fun t ht => by
        rw [hx₁, Function.update_of_ne (Finset.ne_of_mem_erase ht)]
    rw [hx₀t₀] at hR₀
    rw [hx₁t₀, herase] at hR₁
    have hQ : ∏ t ∈ univ.erase t₀, α (x₀ t) ≠ 0 := by
      intro h
      rw [h, mul_zero] at hR₀
      exact zero_ne_one hR₀
    have hα01 : α 0 = α 1 := mul_right_cancel₀ hQ (hR₀.trans hR₁.symm)
    have hpow : α 0 ^ n = 1 := by
      have := hR1 x₀ hpos₀
      rw [hRprod] at this
      rw [← this, ← Fin.prod_const n (α 0)]
      refine Finset.prod_congr rfl fun t _ => ?_
      rcases fin_two_cases (x₀ t) with h | h <;> rw [h]
      exact hα01
    have hα1' : α 0 = 1 := (pow_eq_one_iff_of_nonneg (hα0 0) hn.ne').mp hpow
    have hc := hc0 ⟨t₀, hqt₀⟩
    exact eq_of_mulVec_two_zero_eq h0 ((div_eq_one_iff_eq hc.ne').mp hα1')
  · push Not at hA
    set t : Fin n := ⟨0, hn⟩
    have hSt := hall1 t
    rcases (hq01 t).1.lt_or_eq with hqt | hqt
    · have hqt1 : q t = 1 := le_antisymm (hq01 t).2 (hA t hqt)
      have hc := hc0 ⟨t, by rw [hqt1]; exact one_pos⟩
      simp only [hS, hqt1, sub_self, zero_mul, add_zero, one_mul] at hSt
      exact eq_of_mulVec_two_zero_eq h0 ((div_eq_one_iff_eq hc.ne').mp hSt)
    · have hc := hc1 ⟨t, by rw [← hqt]; exact zero_lt_one⟩
      simp only [hS, ← hqt, zero_mul, sub_zero, one_mul, zero_add] at hSt
      exact eq_of_mulVec_two_one_eq h1 ((div_eq_one_iff_eq hc.ne').mp hSt)

-- For independent environments, the Kelly fraction of the mean environment probability over the
-- horizon is the unique Nash equilibrium of the competitive game.
private lemma isNash_iff_core {o : Matrix (Fin 2) (Fin 2) ℝ} (ho : ∀ i j, 0 ≤ o i j)
    (h0 : o 0 1 < o 0 0) (h1 : o 1 0 < o 1 1) {X : ℕ → Ω → Fin 2} (hX : ∀ t, Measurable (X t))
    (hind : iIndepFun X P) {q : ℕ → ℝ} (hq : ∀ t, P.real {ω | X t ω = 0} = q t)
    {W₀ V₀ : Ω → ℝ} {L : ℝ} (hL : 0 < L) (hW : pdf.IsUniform W₀ (Set.Icc 0 L) P)
    (hV : pdf.IsUniform V₀ (Set.Icc 0 L) P) (hWm : Measurable W₀) (hVm : Measurable V₀)
    (hWV : IndepFun W₀ V₀ P) (hWVX : IndepFun (fun ω => (W₀ ω, V₀ ω)) (fun ω t => X t ω) P)
    {n : ℕ} (hn : 0 < n) (fK : ℝ) (hfK : fK = kellyFraction o ((∑ t ∈ range n, q t) / n))
    (σ : Fin 2 → Set.Icc (0 : ℝ) 1) :
    (competitiveGame P o X W₀ V₀ n).IsNash σ ↔ ∀ i, (σ i : ℝ) = fK := by
  obtain ⟨hself, hlt, hsum, hsumK⟩ := competition_core ho h0 h1 hX hind hq hL hW hV hWm hVm hWV
    hWVX hn fK hfK
  have hfK01 : fK ∈ Set.Icc (0 : ℝ) 1 := hfK ▸ kellyFraction_mem_Icc o _
  have hle : ∀ f ∈ Set.Icc (0 : ℝ) 1,
      competitivePayoff P o X W₀ V₀ n ![f, 1 - f] ![fK, 1 - fK] ≤ 1 / 2 := by
    intro f hf
    by_cases h : f = fK
    · rw [h, hself]
    · exact (hlt f hf h).le
  rw [competitiveGame_isNash_iff]
  constructor
  · rintro ⟨hN0, hN1⟩
    have e1 : (σ 1 : ℝ) = fK := by
      by_contra hne
      have a := hN0 fK hfK01
      have b := hN1 fK hfK01
      have c := hsumK (σ 1)
      have d := hsumK (σ 0)
      have e := hlt (σ 1) (σ 1).2 hne
      have g := hle (σ 0) (σ 0).2
      have hh := hsum (σ 0) (σ 1)
      linarith
    have e0 : (σ 0 : ℝ) = fK := by
      by_contra hne
      have a := hN0 fK hfK01
      have b := hN1 fK hfK01
      have c := hsumK (σ 1)
      have d := hsumK (σ 0)
      have e := hlt (σ 0) (σ 0).2 hne
      have g := hle (σ 1) (σ 1).2
      have hh := hsum (σ 0) (σ 1)
      linarith
    intro i
    rcases fin_two_cases i with rfl | rfl
    · exact e0
    · exact e1
  · intro h
    refine ⟨fun f hf => ?_, fun g hg => ?_⟩
    · rw [h 0, h 1, hself]
      exact hle f hf
    · rw [h 0, h 1, hself]
      exact hle g hg

-- `E[W_n(f) / W_n(f*)] = (p α₁ + (1 - p) α₂) ^ n` for i.i.d. environments, where
-- `αᵢ = ōᵢ(f) / ōᵢ(f*)`.
private lemma integral_ratio_eq {o : Matrix (Fin 2) (Fin 2) ℝ} {X : ℕ → Ω → Fin 2}
    (hX : ∀ t, Measurable (X t)) (hind : iIndepFun X P) {p : ℝ}
    (hp : ∀ t, P.real {ω | X t ω = 0} = p) (n : ℕ) (f g : ℝ) :
    ∫ ω, lineageSize o ![f, 1 - f] (X · ω) n / lineageSize o ![g, 1 - g] (X · ω) n ∂P =
      (p * ((o *ᵥ ![f, 1 - f]) 0 / (o *ᵥ ![g, 1 - g]) 0) +
        (1 - p) * ((o *ᵥ ![f, 1 - f]) 1 / (o *ᵥ ![g, 1 - g]) 1)) ^ n := by
  set α : Fin 2 → ℝ := fun i => (o *ᵥ ![f, 1 - f]) i / (o *ᵥ ![g, 1 - g]) i with hα
  set E : Ω → (Fin n → Fin 2) := fun ω t => X t ω with hE_def
  have hE : Measurable E := measurable_pi_iff.mpr (fun t => hX t)
  have hint : (fun ω => lineageSize o ![f, 1 - f] (X · ω) n / lineageSize o ![g, 1 - g] (X · ω) n)
      = fun ω => (fun x : Fin n → Fin 2 => ∏ t, α (x t)) (E ω) := by
    ext ω
    simp only [lineageSize_eq_fin, hα, hE_def, Finset.prod_div_distrib]
  rw [hint, integral_comp_eq_sum hE (fun x : Fin n → Fin 2 => ∏ t, α (x t))]
  simp only [hE_def, funext_iff, prob_path_eq_pathWeight hX hind (q := fun _ => p) hp]
  rw [sum_pathWeight_mul_prod (fun _ => p) n α, Fin.prod_const]

-- Without fair randomization, the payoff is an average over environment paths of the indicator
-- that one lineage outgrows the other.
private lemma prob_lt_eq_pathSum {o : Matrix (Fin 2) (Fin 2) ℝ} {X : ℕ → Ω → Fin 2}
    (hX : ∀ t, Measurable (X t)) (hind : iIndepFun X P) {q : ℕ → ℝ}
    (hq : ∀ t, P.real {ω | X t ω = 0} = q t) (n : ℕ) (f g : ℝ) :
    P.real {ω | lineageSize o ![g, 1 - g] (X · ω) n < lineageSize o ![f, 1 - f] (X · ω) n} =
      ∑ x : Fin n → Fin 2, pathWeight q x *
        (if pathSize o g x < pathSize o f x then 1 else 0) := by
  set E : Ω → (Fin n → Fin 2) := fun ω t => X t ω with hE_def
  have hE : Measurable E := measurable_pi_iff.mpr (fun t => hX t)
  set T : Set (Fin n → Fin 2) := {x | pathSize o g x < pathSize o f x} with hT
  have hset : {ω | lineageSize o ![g, 1 - g] (X · ω) n < lineageSize o ![f, 1 - f] (X · ω) n} =
      E ⁻¹' T := by
    ext ω
    simp [hE_def, hT, pathSize, lineageSize_eq_fin]
  rw [hset, ← integral_indicator_one (hE (Set.toFinite T).measurableSet)]
  have hcomp : (E ⁻¹' T).indicator (1 : Ω → ℝ) =
      fun ω => (fun x : Fin n → Fin 2 => if pathSize o g x < pathSize o f x then (1 : ℝ) else 0)
        (E ω) := by
    ext ω
    by_cases h : E ω ∈ T
    · simp only [Set.indicator_of_mem (Set.mem_preimage.mpr h), Pi.one_apply]
      simp only [hT, Set.mem_ofPred_eq] at h
      simp [h]
    · simp only [Set.indicator_of_notMem (fun h' => h (Set.mem_preimage.mp h'))]
      simp only [hT, Set.mem_ofPred_eq] at h
      simp [h]
  rw [hcomp, integral_comp_eq_sum hE]
  refine Finset.sum_congr rfl fun x _ => ?_
  congr 1
  simp only [hE_def, funext_iff, prob_path_eq_pathWeight hX hind hq]

private lemma sum_fin_one (F : (Fin 1 → Fin 2) → ℝ) :
    ∑ x : Fin 1 → Fin 2, F x = F ![0] + F ![1] := by
  rw [← (Equiv.funUnique (Fin 1) (Fin 2)).symm.sum_comp, Fin.sum_univ_two]
  congr 1 <;> congr 1 <;> ext i <;> fin_cases i <;> rfl

private lemma sum_fin_two (F : (Fin 2 → Fin 2) → ℝ) :
    ∑ x : Fin 2 → Fin 2, F x = F ![0, 0] + F ![0, 1] + F ![1, 0] + F ![1, 1] := by
  rw [← (piFinTwoEquiv fun _ => Fin 2).symm.sum_comp, Fintype.sum_prod_type, Fin.sum_univ_two,
    Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [piFinTwoEquiv_symm_apply]
  ring_nf
  rfl

-- Without fair randomization, the best response need not be the Kelly fraction, and it depends
-- on the opponent and on the horizon: for `o = diag(2, 2)` and `p = 3 / 5`, the Kelly fraction
-- `3 / 5` is a best response against `1 / 2` at horizon `1` and against `9 / 10` at horizon
-- `2`, but not against `9 / 10` at horizon `1`, where `f = 1` does better.
private lemma without_randomization {X : ℕ → Ω → Fin 2} (hX : ∀ t, Measurable (X t))
    (hind : iIndepFun X P) (hq : ∀ t, P.real {ω | X t ω = 0} = 3 / 5) :
    kellyFraction !![2, 0; 0, 2] (3 / 5) = 3 / 5 ∧
      P.real {ω | lineageSize !![2, 0; 0, 2] ![9 / 10, 1 - 9 / 10] (X · ω) 1 <
          lineageSize !![2, 0; 0, 2] ![3 / 5, 1 - 3 / 5] (X · ω) 1} <
        P.real {ω | lineageSize !![2, 0; 0, 2] ![9 / 10, 1 - 9 / 10] (X · ω) 1 <
          lineageSize !![2, 0; 0, 2] ![1, 1 - 1] (X · ω) 1} ∧
      (∀ f ∈ Set.Icc (0 : ℝ) 1,
        P.real {ω | lineageSize !![2, 0; 0, 2] ![1 / 2, 1 - 1 / 2] (X · ω) 1 <
            lineageSize !![2, 0; 0, 2] ![f, 1 - f] (X · ω) 1} ≤
          P.real {ω | lineageSize !![2, 0; 0, 2] ![1 / 2, 1 - 1 / 2] (X · ω) 1 <
            lineageSize !![2, 0; 0, 2] ![3 / 5, 1 - 3 / 5] (X · ω) 1}) ∧
      (∀ f ∈ Set.Icc (0 : ℝ) 1,
        P.real {ω | lineageSize !![2, 0; 0, 2] ![9 / 10, 1 - 9 / 10] (X · ω) 2 <
            lineageSize !![2, 0; 0, 2] ![f, 1 - f] (X · ω) 2} ≤
          P.real {ω | lineageSize !![2, 0; 0, 2] ![9 / 10, 1 - 9 / 10] (X · ω) 2 <
            lineageSize !![2, 0; 0, 2] ![3 / 5, 1 - 3 / 5] (X · ω) 2}) := by
  have hm0 : ∀ f : ℝ, (!![(2 : ℝ), 0; 0, 2] *ᵥ ![f, 1 - f]) 0 = 2 * f := fun f => by
    rw [mulVec_two_zero]
    simp
  have hm1 : ∀ f : ℝ, (!![(2 : ℝ), 0; 0, 2] *ᵥ ![f, 1 - f]) 1 = 2 * (1 - f) := fun f => by
    rw [mulVec_two_one]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one, Matrix.cons_val_zero,
      Matrix.empty_val', Matrix.cons_val_fin_one]
    ring
  have hU1 : ∀ f g : ℝ,
      P.real {ω | lineageSize !![2, 0; 0, 2] ![g, 1 - g] (X · ω) 1 <
          lineageSize !![2, 0; 0, 2] ![f, 1 - f] (X · ω) 1} =
        3 / 5 * (if 2 * g < 2 * f then 1 else 0) +
          2 / 5 * (if 2 * (1 - g) < 2 * (1 - f) then 1 else 0) := by
    intro f g
    rw [prob_lt_eq_pathSum hX hind hq, sum_fin_one]
    simp [pathWeight, pathSize, envWeight, hm0, hm1]
    norm_num
  have hU2 : ∀ f g : ℝ,
      P.real {ω | lineageSize !![2, 0; 0, 2] ![g, 1 - g] (X · ω) 2 <
          lineageSize !![2, 0; 0, 2] ![f, 1 - f] (X · ω) 2} =
        9 / 25 * (if 2 * g * (2 * g) < 2 * f * (2 * f) then 1 else 0) +
          12 / 25 * (if 2 * g * (2 * (1 - g)) < 2 * f * (2 * (1 - f)) then 1 else 0) +
          4 / 25 *
            (if 2 * (1 - g) * (2 * (1 - g)) < 2 * (1 - f) * (2 * (1 - f)) then 1 else 0) := by
    intro f g
    rw [prob_lt_eq_pathSum hX hind hq, sum_fin_two]
    simp [pathWeight, pathSize, envWeight, Fin.prod_univ_two, mul_comm]
    split_ifs <;> norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [kellyFraction, kellyLinear]
    norm_num
  · rw [hU1, hU1]
    norm_num
  · intro f hf
    rw [hU1, hU1]
    norm_num
    split_ifs <;> linarith
  · intro f hf
    rw [hU2, hU2]
    norm_num
    split_ifs with h1 h2 h3 <;> nlinarith [hf.1, hf.2]

end CompetitionTwo

/-! ### The main theorem -/

section Main

open Finset

/-- **Kelly bet-hedging as the unique competitive equilibrium.** Let `P` be a probability measure.

* **`k` environments.** Let `o` be a `k × k` fitness matrix, phenotype `j` having fitness `o i j`
  in environment `i`, with `0 ≤ o i j`, `o i j < o i i` for `j ≠ i` and `1 < o i i`, and let the
  environments `X t` be measurable and independent with `P(X t = i) = p i`, for a point `p` of
  the simplex. Write `ō_i(f) = ∑ j, o i j * f j`, `W_n(f) = ∏_{t < n} ō_{X t}(f)`, the lineage
  size, and `H_i` for the number of generations `t < n` with `X t = i`. Then for every `n` the
  count vector `H = (H_i)` has under `P` the multinomial law with `n` trials and cell
  probabilities `p`; for every strategy `f` of the simplex, `W_n(f) = ∏ i, ō_i(f) ^ H_i`, and
  almost surely `W_n(f) ^ (1 / n)` tends to the growth rate `G(f) = ∏ i, ō_i(f) ^ p i`; a Kelly
  strategy, maximizing `G` over the simplex, exists; and `f` maximizes `G` exactly when
  `G(f) > 0` and `f` maximizes `E[log W_1]` among the strategies of positive growth rate.
* **Two environments.** Index the environments and the phenotypes `1, 2` by `0, 1`, and let
  `0 ≤ o i j`, `o₀₁ < o₀₀`, `o₁₀ < o₁₁`, `1 < o₀₀` and `1 < o₁₁`. For `p ∈ [0, 1]`, the
  probability of environment `0`, the strategies maximizing `G = growthRate o ![p, 1 - p]` over
  the simplex are exactly those whose coordinate `0` is the Kelly fraction `f_Kelly(p)`. With
  `ℓ(p) = (1 - p) o₀₁ / (o₀₁ - o₀₀) + p o₁₁ / (o₁₁ - o₁₀)`, if `ℓ(p₋) = 0` and `ℓ(p₊) = 1`, then
  `f_Kelly(p) = ℓ(p)` for `p ∈ [p₋, p₊]`, `f_Kelly(p) = 0` for `p ≤ p₋` and `f_Kelly(p) = 1` for
  `p ≥ p₊`.
* **The competitive game.** Let the environments be measurable and independent with
  `P(X t = 0) = p`, and let the initial sizes `W₀` and `V₀` be measurable, independent, uniform on
  `[0, L]` for some `L > 0`, and jointly independent of the environment sequence. Write
  `f* = f_Kelly(p)` and `M_n(f, g) = P(V₀ W_n(g) < W₀ W_n(f))`, the competitive payoff, a number
  `f` standing for the strategy `![f, 1 - f]`. Then for every horizon `n`:
  `E[W_n(f) / W_n(f*)] ≤ 1` for every `f ∈ [0, 1]`, and `M_n(f, g) + M_n(g, f) ≤ 1` for all real
  `f` and `g`. If moreover `n ≥ 1`, then: for `ℓ(p₋) = 0` and `ℓ(p₊) = 1`, the expectation
  `E[W_n(f) / W_n(f*)]` equals `1` for every `f ∈ [0, 1]` exactly when `0 < p < 1` and
  `p₋ ≤ p ≤ p₊`; `M_n(f*, f*) = 1 / 2` and `M_n(f, f*) < 1 / 2` for every `f ∈ [0, 1]` with
  `f ≠ f*`; and a profile of the competitive game is a Nash equilibrium exactly when both lineages
  play `f*`.
* **Independent, not identically distributed environments.** If instead `P(X t = 0) = q t`, then
  for every horizon `n ≥ 1`, with `f*` the Kelly fraction of the mean `(∑_{t < n} q t) / n`,
  again `M_n(f*, f*) = 1 / 2`, `M_n(f, f*) < 1 / 2` for every `f ∈ [0, 1]` with `f ≠ f*`, and a
  profile is a Nash equilibrium exactly when both lineages play `f*`.
* **Without fair randomization.** For the payoff `P(W_n(g) < W_n(f))` the best response need not
  be the Kelly fraction, and it depends on `g` and `n`: for the fitness matrix `o = diag(2, 2)`
  and measurable independent environments with `P(X t = 0) = 3 / 5`, the Kelly fraction is
  `3 / 5`; against `g = 9 / 10` at horizon `1` the strategy `1` does strictly better than `3 / 5`;
  and `3 / 5` does at least as well as every `f ∈ [0, 1]` against `g = 1 / 2` at horizon `1` and
  against `g = 9 / 10` at horizon `2`.

Source: O. Tal and T. D. Tran, "Adaptive bet-hedging revisited: considerations of risk and time
horizon", Bulletin of Mathematical Biology 82 (2020), Article 50, Eqs. (2)–(5), Appendix A,
Appendices G–I (Propositions 1–4) and Appendix M; the argument is the competitive optimality
argument of R. M. Bell and T. M. Cover, "Competitive optimality of logarithmic investment",
Mathematics of Operations Research 5 (1980), 161–166. -/
theorem kelly_bet_hedging_unique_competitive_equilibrium {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] :
    (∀ (k : ℕ) (o : Matrix (Fin k) (Fin k) ℝ) (p : StdSimplex ℝ (Fin k)) (X : ℕ → Ω → Fin k),
      (∀ i j, 0 ≤ o i j) → (∀ i j, j ≠ i → o i j < o i i) → (∀ i, 1 < o i i) →
      (∀ t, Measurable (X t)) → iIndepFun X P → (∀ t i, P.real {ω | X t ω = i} = p.weights i) →
      (∀ (f : StdSimplex ℝ (Fin k)) (n : ℕ) (ω : Ω), lineageSize o f.weights (X · ω) n =
          ∏ i, (o *ᵥ f.weights) i ^ #{t ∈ range n | X t ω = i}) ∧
      (∀ n : ℕ, HasLaw (fun ω i => #{t ∈ range n | X t ω = i})
        (multinomial n p.weights (fun i => p.weights_nonneg i) p.total_of_fintype).toMeasure P) ∧
      (∀ f : StdSimplex ℝ (Fin k), ∀ᵐ ω ∂P,
        Tendsto (fun n : ℕ => lineageSize o f.weights (X · ω) n ^ (1 / (n : ℝ))) atTop
          (𝓝 (growthRate o p.weights f.weights))) ∧
      (∃ f : StdSimplex ℝ (Fin k), ∀ g : StdSimplex ℝ (Fin k),
        growthRate o p.weights g.weights ≤ growthRate o p.weights f.weights) ∧
      ∀ f : StdSimplex ℝ (Fin k),
        (∀ g : StdSimplex ℝ (Fin k),
            growthRate o p.weights g.weights ≤ growthRate o p.weights f.weights) ↔
          0 < growthRate o p.weights f.weights ∧ ∀ g : StdSimplex ℝ (Fin k),
            0 < growthRate o p.weights g.weights →
            ∫ ω, Real.log (lineageSize o g.weights (X · ω) 1) ∂P ≤
              ∫ ω, Real.log (lineageSize o f.weights (X · ω) 1) ∂P) ∧
    (∀ o : Matrix (Fin 2) (Fin 2) ℝ, (∀ i j, 0 ≤ o i j) → o 0 1 < o 0 0 → o 1 0 < o 1 1 →
      1 < o 0 0 → 1 < o 1 1 →
      (∀ p ∈ Set.Icc (0 : ℝ) 1, ∀ f : StdSimplex ℝ (Fin 2),
        (∀ g : StdSimplex ℝ (Fin 2),
            growthRate o ![p, 1 - p] g.weights ≤ growthRate o ![p, 1 - p] f.weights) ↔
          f.weights 0 = kellyFraction o p) ∧
      ∀ pMinus pPlus : ℝ, kellyLinear o pMinus = 0 → kellyLinear o pPlus = 1 →
        (∀ p ∈ Set.Icc pMinus pPlus, kellyFraction o p = kellyLinear o p) ∧
        (∀ p ≤ pMinus, kellyFraction o p = 0) ∧ ∀ p, pPlus ≤ p → kellyFraction o p = 1) ∧
    (∀ (o : Matrix (Fin 2) (Fin 2) ℝ) (p : ℝ) (X : ℕ → Ω → Fin 2) (W₀ V₀ : Ω → ℝ) (L : ℝ),
      (∀ i j, 0 ≤ o i j) → o 0 1 < o 0 0 → o 1 0 < o 1 1 → 1 < o 0 0 → 1 < o 1 1 →
      (∀ t, Measurable (X t)) → iIndepFun X P → (∀ t, P.real {ω | X t ω = 0} = p) → 0 < L →
      Measurable W₀ → Measurable V₀ → pdf.IsUniform W₀ (Set.Icc 0 L) P →
      pdf.IsUniform V₀ (Set.Icc 0 L) P → IndepFun W₀ V₀ P →
      IndepFun (fun ω => (W₀ ω, V₀ ω)) (fun ω t => X t ω) P →
      ∀ n : ℕ,
        (∀ f ∈ Set.Icc (0 : ℝ) 1, ∫ ω, lineageSize o ![f, 1 - f] (X · ω) n /
            lineageSize o ![kellyFraction o p, 1 - kellyFraction o p] (X · ω) n ∂P ≤ 1) ∧
        (∀ f g : ℝ, competitivePayoff P o X W₀ V₀ n ![f, 1 - f] ![g, 1 - g] +
          competitivePayoff P o X W₀ V₀ n ![g, 1 - g] ![f, 1 - f] ≤ 1) ∧
        (0 < n →
          (∀ pMinus pPlus : ℝ, kellyLinear o pMinus = 0 → kellyLinear o pPlus = 1 →
            ((∀ f ∈ Set.Icc (0 : ℝ) 1, ∫ ω, lineageSize o ![f, 1 - f] (X · ω) n /
                lineageSize o ![kellyFraction o p, 1 - kellyFraction o p] (X · ω) n ∂P = 1) ↔
              0 < p ∧ p < 1 ∧ pMinus ≤ p ∧ p ≤ pPlus)) ∧
          competitivePayoff P o X W₀ V₀ n ![kellyFraction o p, 1 - kellyFraction o p]
            ![kellyFraction o p, 1 - kellyFraction o p] = 1 / 2 ∧
          (∀ f ∈ Set.Icc (0 : ℝ) 1, f ≠ kellyFraction o p →
            competitivePayoff P o X W₀ V₀ n ![f, 1 - f]
              ![kellyFraction o p, 1 - kellyFraction o p] < 1 / 2) ∧
          ∀ σ : Fin 2 → Set.Icc (0 : ℝ) 1,
            (competitiveGame P o X W₀ V₀ n).IsNash σ ↔ ∀ i, (σ i : ℝ) = kellyFraction o p)) ∧
    (∀ (o : Matrix (Fin 2) (Fin 2) ℝ) (q : ℕ → ℝ) (X : ℕ → Ω → Fin 2) (W₀ V₀ : Ω → ℝ) (L : ℝ),
      (∀ i j, 0 ≤ o i j) → o 0 1 < o 0 0 → o 1 0 < o 1 1 → 1 < o 0 0 → 1 < o 1 1 →
      (∀ t, Measurable (X t)) → iIndepFun X P → (∀ t, P.real {ω | X t ω = 0} = q t) → 0 < L →
      Measurable W₀ → Measurable V₀ → pdf.IsUniform W₀ (Set.Icc 0 L) P →
      pdf.IsUniform V₀ (Set.Icc 0 L) P → IndepFun W₀ V₀ P →
      IndepFun (fun ω => (W₀ ω, V₀ ω)) (fun ω t => X t ω) P →
      ∀ n : ℕ, 0 < n →
        let fK := kellyFraction o ((∑ t ∈ range n, q t) / n)
        competitivePayoff P o X W₀ V₀ n ![fK, 1 - fK] ![fK, 1 - fK] = 1 / 2 ∧
          (∀ f ∈ Set.Icc (0 : ℝ) 1, f ≠ fK →
            competitivePayoff P o X W₀ V₀ n ![f, 1 - f] ![fK, 1 - fK] < 1 / 2) ∧
          ∀ σ : Fin 2 → Set.Icc (0 : ℝ) 1,
            (competitiveGame P o X W₀ V₀ n).IsNash σ ↔ ∀ i, (σ i : ℝ) = fK) ∧
    ∀ X : ℕ → Ω → Fin 2, (∀ t, Measurable (X t)) → iIndepFun X P →
      (∀ t, P.real {ω | X t ω = 0} = 3 / 5) →
      kellyFraction !![2, 0; 0, 2] (3 / 5) = 3 / 5 ∧
        P.real {ω | lineageSize !![2, 0; 0, 2] ![9 / 10, 1 - 9 / 10] (X · ω) 1 <
            lineageSize !![2, 0; 0, 2] ![3 / 5, 1 - 3 / 5] (X · ω) 1} <
          P.real {ω | lineageSize !![2, 0; 0, 2] ![9 / 10, 1 - 9 / 10] (X · ω) 1 <
            lineageSize !![2, 0; 0, 2] ![1, 1 - 1] (X · ω) 1} ∧
        (∀ f ∈ Set.Icc (0 : ℝ) 1,
          P.real {ω | lineageSize !![2, 0; 0, 2] ![1 / 2, 1 - 1 / 2] (X · ω) 1 <
              lineageSize !![2, 0; 0, 2] ![f, 1 - f] (X · ω) 1} ≤
            P.real {ω | lineageSize !![2, 0; 0, 2] ![1 / 2, 1 - 1 / 2] (X · ω) 1 <
              lineageSize !![2, 0; 0, 2] ![3 / 5, 1 - 3 / 5] (X · ω) 1}) ∧
        ∀ f ∈ Set.Icc (0 : ℝ) 1,
          P.real {ω | lineageSize !![2, 0; 0, 2] ![9 / 10, 1 - 9 / 10] (X · ω) 2 <
              lineageSize !![2, 0; 0, 2] ![f, 1 - f] (X · ω) 2} ≤
            P.real {ω | lineageSize !![2, 0; 0, 2] ![9 / 10, 1 - 9 / 10] (X · ω) 2 <
              lineageSize !![2, 0; 0, 2] ![3 / 5, 1 - 3 / 5] (X · ω) 2} := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k o p X ho hlt hone hX hind hlaw
    have hdiag : ∀ i, 0 < o i i := fun i => zero_lt_one.trans (hone i)
    refine ⟨fun f n ω => lineageSize_eq_prod_pow o f.weights _ n,
      fun n => MathlibExt.Probability.Statistics.ExactTests.hasLaw_counts_multinomial hX hind hlaw
        (fun i => p.weights_nonneg i) p.total_of_fintype n,
      fun f => tendsto_lineageSize_rpow_ae ho (fun j => f.weights_nonneg j) hX hind hlaw,
      exists_forall_growthRate_le o p, fun f => forall_growthRate_le_iff ho hdiag hX hlaw f⟩
  · intro o ho h0 h1 _ _
    refine ⟨fun p hp f => forall_growthRate_two_le_iff ho h0 h1 hp.1 hp.2 f,
      fun pMinus pPlus hlm hlp => ⟨fun p hp => kellyFraction_eq_kellyLinear ho h0 h1 hlm hlp hp,
        fun p hp => kellyFraction_eq_zero ho h0 h1 hlm hp,
        fun p hp => kellyFraction_eq_one ho h0 h1 hlp hp⟩⟩
  · intro o p X W₀ V₀ L ho h0 h1 _ _ hX hind hp hL hWm hVm hW hV hWV hWVX n
    have hp01 : 0 ≤ p ∧ p ≤ 1 := ⟨hp 0 ▸ measureReal_nonneg, hp 0 ▸ measureReal_le_one⟩
    have hmean : 0 < n → (∑ _t ∈ range n, p) / n = p := fun hn => by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      field_simp
    have hS0 : ∀ f ∈ Set.Icc (0 : ℝ) 1, 0 ≤
        p * ((o *ᵥ ![f, 1 - f]) 0 / (o *ᵥ ![kellyFraction o p, 1 - kellyFraction o p]) 0) +
          (1 - p) * ((o *ᵥ ![f, 1 - f]) 1 /
            (o *ᵥ ![kellyFraction o p, 1 - kellyFraction o p]) 1) := fun f hf => by
      have hK := kellyFraction_mem_Icc o p
      refine add_nonneg (mul_nonneg hp01.1 (div_nonneg ?_ ?_))
        (mul_nonneg (sub_nonneg.mpr hp01.2) (div_nonneg ?_ ?_)) <;>
      exact mulVec_two_nonneg ho (by first | exact hf.1 | exact hK.1)
        (by first | exact hf.2 | exact hK.2) _
    refine ⟨fun f hf => ?_, payoff_add_le hX hind hp hW hV hWm hVm hWV hWVX n, fun hn => ?_⟩
    · rw [integral_ratio_eq hX hind hp n f (kellyFraction o p)]
      exact pow_le_one₀ (hS0 f hf) (kellyFraction_ratio_le ho h0 h1 hp01.1 hp01.2 hf.1 hf.2)
    · obtain ⟨hself, hltK, -, -⟩ := competition_core ho h0 h1 hX hind (q := fun _ => p) hp hL hW
        hV hWm hVm hWV hWVX hn (kellyFraction o p) (by rw [hmean hn])
      refine ⟨fun pMinus pPlus hlm hlp => ?_, hself, hltK, fun σ =>
        isNash_iff_core ho h0 h1 hX hind (q := fun _ => p) hp hL hW hV hWm hVm hWV hWVX hn
          (kellyFraction o p) (by rw [hmean hn]) σ⟩
      simp only [integral_ratio_eq hX hind hp n _ (kellyFraction o p)]
      rw [show (∀ f ∈ Set.Icc (0 : ℝ) 1,
          (p * ((o *ᵥ ![f, 1 - f]) 0 / (o *ᵥ ![kellyFraction o p, 1 - kellyFraction o p]) 0) +
            (1 - p) * ((o *ᵥ ![f, 1 - f]) 1 /
              (o *ᵥ ![kellyFraction o p, 1 - kellyFraction o p]) 1)) ^ n = 1) ↔
          (∀ f ∈ Set.Icc (0 : ℝ) 1,
          p * ((o *ᵥ ![f, 1 - f]) 0 / (o *ᵥ ![kellyFraction o p, 1 - kellyFraction o p]) 0) +
            (1 - p) * ((o *ᵥ ![f, 1 - f]) 1 /
              (o *ᵥ ![kellyFraction o p, 1 - kellyFraction o p]) 1) = 1) from
        forall₂_congr fun f hf => pow_eq_one_iff_of_nonneg (hS0 f hf) hn.ne',
        kellyFraction_ratio_eq_one_iff ho h0 h1 hp01.1 hp01.2, ← hlm, ← hlp,
        (kellyLinear_strictMono ho h0 h1).le_iff_le, (kellyLinear_strictMono ho h0 h1).le_iff_le]
  · intro o q X W₀ V₀ L ho h0 h1 _ _ hX hind hq hL hWm hVm hW hV hWV hWVX n hn fK
    obtain ⟨hself, hltK, -, -⟩ := competition_core ho h0 h1 hX hind hq hL hW hV hWm hVm hWV hWVX
      hn fK rfl
    exact ⟨hself, hltK, fun σ =>
      isNash_iff_core ho h0 h1 hX hind hq hL hW hV hWm hVm hWV hWVX hn fK rfl σ⟩
  · intro X hX hind hq
    exact without_randomization hX hind hq

end Main

end Domains.Biology.Ecology.KellyBetHedging
