/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.MoranGameGraphShapes
public import MathlibExt.Probability.Distributions.Hypergeometric
public import MathlibExt.Probability.MarkovChain.BirthDeathAbsorption
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
import MathlibExt.Analysis.SpecialFunctions.SigmoidRatio
import MathlibExt.Probability.MarkovChain.AbelResolvent
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rank invariance of strategy abundance under the Fermi imitation rule

A well-mixed population of `N` individuals plays a game. In the pairwise comparison process a
focal individual with payoff `π_f` compares itself with a model individual with payoff `π_m` and
adopts the model's strategy with probability `f(β (π_m - π_f))`, for an imitation function `f`
and a selection intensity `β`. When a mutant type meets a resident type and `k` of the `N`
individuals are mutants, with payoff advantage `Δ k` over the residents, the number of mutants
goes up by one with weight `T⁺(k) = (k / N) ((N - k) / N) f(β Δ k)` (`upStep`) and down by one
with weight `T⁻(k) = (k / N) ((N - k) / N) f(-β Δ k)` (`downStep`). For `N ≠ 0` and
`0 < f ≤ 1` this is a birth–death chain on `{0, …, N}` whose endpoints absorb, and a single
mutant fixes with probability `ρ = 1 / (1 + ∑_{k=1}^{N-1} ∏_{m=1}^{k} T⁻(m) / T⁺(m))`
(`fixation`, `tendsto_fixation`).

With rare mutations, Wu, García, Hauert and Traulsen follow the population along the embedded
chain on its monomorphic states: from the state where all play `j`, a single `i` mutant arises
with probability `μ / d` and fixes with probability `ρ i j` (`embeddedChain`, for `d`
strategies). For a nonempty set of strategies, `0 < μ ≤ 1` and `0 < ρ i j ≤ 1` whenever `i ≠ j`,
this chain has exactly one stationary distribution (`existsUnique_stationary_embeddedChain`),
whose entries are the abundances that rank the strategies.

For two strategies, let `Δπ(j) = π₁(j) - π₂(j)` be the payoff difference when `j` individuals
play strategy 1, and `ρ₁₂`, `ρ₂₁` the fixation probabilities of a single strategy-1 and a single
strategy-2 mutant (`twoStrategyFixation`). For every positive `f`, `N ≠ 0` and `0 < μ ≤ 1`,
`ρ₁₂ / ρ₂₁ = ∏_{j=1}^{N-1} f(β Δπ(j)) / f(-β Δπ(j))`, the stationary distribution is
`(ρ₁₂, ρ₂₁) / (ρ₁₂ + ρ₂₁)`, and strategy 1 is the more abundant iff `ρ₁₂ > ρ₂₁`. For the Fermi
function `f = Real.sigmoid`, `f(x) = 1 / (1 + e^{-x})`, `f(x) / f(-x) = e^x`
(`Real.sigmoid_div_sigmoid_neg`), so `ρ₁₂ / ρ₂₁ = exp(β ∑_{j=1}^{N-1} Δπ(j))`, the abundance of
strategy 1 is `f(β ∑_{j=1}^{N-1} Δπ(j))`, and for every `β > 0` the ranking is given by the sign
of `∑_{j=1}^{N-1} Δπ(j)`, the same at every selection intensity; the difference of the two
abundances has derivative `∑_{j=1}^{N-1} Δπ(j) / 2` at `β = 0` (`fermi_rank_invariance`). These
results hold for every sequence `Δπ`, such as the payoff differences `groupAdvantage` of a group
game and `matrixAdvantage` of a matrix game. With groups of two players the two agree at
`0 < j < N` (`groupAdvantage_two`), the values that the fixation formula reads (`fixation_eq`).

For the softsign imitation function `f(x) = (1 + x / (1 + |x|)) / 2`, which is continuously
differentiable with `f' > 0`, `f(x) / f(-x)` is not an exponential, and in a three-player game in
a population of `4` strategy 1 is the more abundant for `0 < β < 1/2` and strategy 2 for
`β > 1/2` (`rank_change_softsign`). Wu, García, Hauert and Traulsen give such an example for the
rescaled error function `(1 + erf x) / 2`. For three strategies their Theorem 1 constructs
`3 × 3` matrix games in which two strategies change rank at a chosen selection intensity.

## Main definitions

* `upStep`, `downStep`: the step weights `T⁺` and `T⁻` of the pairwise comparison process.
* `fixation`: the fixation formula `ρ`.
* `embeddedChain`: the embedded chain on the monomorphic states.
* `groupAdvantage`, `matrixAdvantage`: the payoff differences of two-strategy group games and of
  two strategies of a matrix game.

## Main results

* `tendsto_fixation`: for `N ≠ 0` and `0 < f ≤ 1`, the chain is stochastic, its endpoints
  absorb, and the probability that the chain started from one mutant is at `N` after `n` steps
  tends to `fixation f β N Δ`.
* `existsUnique_stationary_embeddedChain`: for a nonempty finite set of strategies, `0 < μ ≤ 1`
  and `0 < ρ i j ≤ 1` whenever `i ≠ j`, the embedded chain is stochastic and has exactly one
  stationary distribution.
* `fermi_rank_invariance`: for `N ≠ 0` and `0 < μ ≤ 1`, the two-strategy ratio formula and
  abundance criterion for every positive `f`, and the rank invariance under the Fermi rule.
* `rank_change_softsign`: for `0 < μ ≤ 1`, the imitation function `(1 + x / (1 + |x|)) / 2` and
  a three-player game whose ranking changes at `β = 1/2`.

## References

* B. Wu, J. García, C. Hauert and A. Traulsen, *Extrapolating weak selection in evolutionary
  games*, PLoS Comput. Biol. 9 (2013) e1003381, Results ("Games with two strategies", Figure 2;
  "Games with three strategies", Theorem 1), Methods, and Supporting Information, Sections 1–3.
* C. S. Gokhale and A. Traulsen, *Evolutionary games in the multiverse*, Proc. Natl. Acad. Sci.
  USA 107 (2010) 5500–5504, Model and Results (payoffs of multiplayer games and their
  hypergeometric sampling in finite populations).
-/

@[expose] public section

open Filter Finset Matrix
open scoped Topology

namespace Domains.Biology.Ecology.PairwiseComparisonRanking

open MathlibExt.Probability.BirthDeathChain ProbabilityTheory

/-! ### The pairwise comparison process -/

/-- **Up-step weight of the pairwise comparison process.** For an imitation function `f`, a
selection intensity `β`, a population size `N` and a payoff advantage `Δ k` of a mutant over a
resident when `k` individuals are mutants, `T⁺(k) = (k / N) ((N - k) / N) f(β Δ k)`. The
definition accepts any real `β`, any `Δ` and any function `f`, with `x / 0` read as `0`; the
process uses it at `0 ≤ k ≤ N`.

Source: B. Wu, J. García, C. Hauert and A. Traulsen, "Extrapolating weak selection in
evolutionary games", PLoS Comput. Biol. 9 (2013) e1003381, Supporting Information, Section 2,
Eq. (3). -/
noncomputable def upStep (f : ℝ → ℝ) (β : ℝ) (N : ℕ) (Δ : ℕ → ℝ) (k : ℕ) : ℝ :=
  (k : ℝ) / N * (((N : ℝ) - k) / N) * f (β * Δ k)

/-- **Down-step weight of the pairwise comparison process.** For an imitation function `f`, a
selection intensity `β`, a population size `N` and a payoff advantage `Δ k` of a mutant over a
resident when `k` individuals are mutants, `T⁻(k) = (k / N) ((N - k) / N) f(-β Δ k)`. The
definition accepts any real `β`, any `Δ` and any function `f`, with `x / 0` read as `0`; the
process uses it at `0 ≤ k ≤ N`.

Source: B. Wu, J. García, C. Hauert and A. Traulsen, "Extrapolating weak selection in
evolutionary games", PLoS Comput. Biol. 9 (2013) e1003381, Supporting Information, Section 2,
Eq. (3). -/
noncomputable def downStep (f : ℝ → ℝ) (β : ℝ) (N : ℕ) (Δ : ℕ → ℝ) (k : ℕ) : ℝ :=
  (k : ℝ) / N * (((N : ℝ) - k) / N) * f (-(β * Δ k))

/-- **Fixation formula of the pairwise comparison process.** For an imitation function `f`, a
selection intensity `β`, a population size `N` and a payoff advantage `Δ`,
`ρ = 1 / S(N)`, where `S(N) = ∑_{k=0}^{N-1} ∏_{m=1}^{k} T⁻(m) / T⁺(m)` is the scale function
`MathlibExt.Probability.BirthDeathChain.scale` of the birth–death chain with up-step weights
`T⁺ = upStep f β N Δ` and down-step weights `T⁻ = downStep f β N Δ`; the empty product is `1`,
so for `N ≥ 1`, `ρ = 1 / (1 + ∑_{k=1}^{N-1} ∏_{m=1}^{k} T⁻(m) / T⁺(m))`, and at `N = 0`,
`S(0) = 0` and `ρ = 0`. The definition accepts any real `β`, any `Δ` and any function `f`, with
`x / 0` read as `0`.

Source: B. Wu, J. García, C. Hauert and A. Traulsen, "Extrapolating weak selection in
evolutionary games", PLoS Comput. Biol. 9 (2013) e1003381, Supporting Information, Section 2,
Eq. (4). -/
noncomputable def fixation (f : ℝ → ℝ) (β : ℝ) (N : ℕ) (Δ : ℕ → ℝ) : ℝ :=
  (scale (upStep f β N Δ) (downStep f β N Δ) N)⁻¹

variable {f : ℝ → ℝ} {β : ℝ} {N : ℕ} {Δ : ℕ → ℝ}

-- The two step weights share the factor `(k / N) ((N - k) / N)`, positive at `0 < k < N`.
private theorem step_factor_pos {N k : ℕ} (hk0 : 0 < k) (hkN : k < N) :
    0 < (k : ℝ) / N * (((N : ℝ) - k) / N) := by
  have hk : (0 : ℝ) < k := by exact_mod_cast hk0
  have hkN' : (k : ℝ) < N := by exact_mod_cast hkN
  have hN : (0 : ℝ) < N := hk.trans hkN'
  have hNk : (0 : ℝ) < (N : ℝ) - k := by linarith
  positivity

-- The step factor `(k / N) ((N - k) / N)` lies in `[0, 1 / 4]` at the states `k ≤ N`.
private theorem step_factor_mem {N k : ℕ} (hkN : k ≤ N) :
    0 ≤ (k : ℝ) / N * (((N : ℝ) - k) / N) ∧ (k : ℝ) / N * (((N : ℝ) - k) / N) ≤ 1 / 4 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hkN' : (k : ℝ) ≤ N := by exact_mod_cast hkN
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hNk : (0 : ℝ) ≤ (N : ℝ) - k := by linarith
  refine ⟨by positivity, ?_⟩
  have hx : ((N : ℝ) - k) / N = 1 - (k : ℝ) / N := by field_simp
  rw [hx]
  nlinarith [sq_nonneg ((k : ℝ) / N - 1 / 2)]

-- The step weights vanish at the absorbing states `0` and `N`.
theorem upStep_zero : upStep f β N Δ 0 = 0 := by simp [upStep]

theorem upStep_self : upStep f β N Δ N = 0 := by simp [upStep]

theorem downStep_zero : downStep f β N Δ 0 = 0 := by simp [downStep]

theorem downStep_self : downStep f β N Δ N = 0 := by simp [downStep]

-- At an interior state the ratio of the step weights is the ratio of imitation probabilities.
theorem downStep_div_upStep {k : ℕ} (hk0 : 0 < k) (hkN : k < N) :
    downStep f β N Δ k / upStep f β N Δ k = f (-(β * Δ k)) / f (β * Δ k) := by
  unfold downStep upStep
  exact mul_div_mul_left _ _ (step_factor_pos hk0 hkN).ne'

-- **The fixation formula in terms of the imitation function.** For any `f`, `β`, `N` and `Δ`,
-- `ρ = (∑_{k=0}^{N-1} ∏_{m=1}^{k} f(-β Δ m) / f(β Δ m))⁻¹`.
theorem fixation_eq (f : ℝ → ℝ) (β : ℝ) (N : ℕ) (Δ : ℕ → ℝ) :
    fixation f β N Δ =
      (∑ k ∈ range N, ∏ m ∈ range k, f (-(β * Δ (m + 1))) / f (β * Δ (m + 1)))⁻¹ := by
  unfold fixation scale
  congr 1
  refine sum_congr rfl fun k hk => ?_
  unfold rho
  refine prod_congr rfl fun m hm => ?_
  rw [mem_range] at hk hm
  exact downStep_div_upStep (Nat.succ_pos m) (by omega)

-- The sum in the fixation formula is at least its first term, `1`.
private theorem one_le_sum_prod (hf : ∀ x, 0 < f x) (hN : N ≠ 0) :
    1 ≤ ∑ k ∈ range N, ∏ m ∈ range k, f (-(β * Δ (m + 1))) / f (β * Δ (m + 1)) := by
  have h0 : (0 : ℕ) ∈ range N := mem_range.2 (Nat.pos_of_ne_zero hN)
  have := single_le_sum (f := fun k => ∏ m ∈ range k, f (-(β * Δ (m + 1))) / f (β * Δ (m + 1)))
    (fun k _ => (prod_pos fun m _ => div_pos (hf _) (hf _)).le) h0
  simpa using this

-- For a positive imitation function and `N ≠ 0`, the fixation formula lies in `(0, 1]`.
theorem fixation_pos (hf : ∀ x, 0 < f x) (hN : N ≠ 0) : 0 < fixation f β N Δ := by
  rw [fixation_eq]
  exact inv_pos.2 (lt_of_lt_of_le one_pos (one_le_sum_prod hf hN))

theorem fixation_le_one (hf : ∀ x, 0 < f x) (hN : N ≠ 0) : fixation f β N Δ ≤ 1 := by
  rw [fixation_eq]
  exact inv_le_one_of_one_le₀ (one_le_sum_prod hf hN)

-- **Neutral selection.** At `β = 0` and with `f(0) ≠ 0`, every fixation formula is `1 / N`.
theorem fixation_zero (hf0 : f 0 ≠ 0) : fixation f 0 N Δ = 1 / N := by
  rw [fixation_eq]
  simp [hf0]

/-- **Fixation probability of a single mutant in the pairwise comparison process.** Let `N ≠ 0`
and let `f` be an imitation function with `0 < f(x) ≤ 1` for every `x`. For every selection
intensity `β` and payoff advantage `Δ`, the step weights `T⁺ = upStep f β N Δ` and
`T⁻ = downStep f β N Δ` make `P = Matrix.of (prob T⁺ T⁻ N)` a stochastic matrix on
`{0, …, N}` with `P(0, 0) = P(N, N) = 1`, so that `0` and `N` absorb, and the probability
`Pⁿ(1, N)` that the chain started from one mutant is at `N` after `n` steps tends to
`ρ = fixation f β N Δ` as `n → ∞`. Wu, García, Hauert and Traulsen take `f(x)` to be a
probability for every real `x` (Results, first paragraph) with `f'(x) > 0` for every `x`
(Methods).

Source: B. Wu, J. García, C. Hauert and A. Traulsen, "Extrapolating weak selection in
evolutionary games", PLoS Comput. Biol. 9 (2013) e1003381, Supporting Information, Section 2,
Eqs. (3) and (4); the limit is `MathlibExt.Probability.BirthDeathChain.tendsto_pow_apply_last`. -/
theorem tendsto_fixation (hf : ∀ x, 0 < f x) (hf1 : ∀ x, f x ≤ 1) (hN : N ≠ 0) (β : ℝ)
    (Δ : ℕ → ℝ) :
    Matrix.of (prob (upStep f β N Δ) (downStep f β N Δ) N) ∈ rowStochastic ℝ (Fin (N + 1)) ∧
      Matrix.of (prob (upStep f β N Δ) (downStep f β N Δ) N) 0 0 = 1 ∧
      Matrix.of (prob (upStep f β N Δ) (downStep f β N Δ) N) (Fin.last N) (Fin.last N) = 1 ∧
      Tendsto (fun n => (Matrix.of (prob (upStep f β N Δ) (downStep f β N Δ) N) ^ n)
        ⟨1, by omega⟩ (Fin.last N)) atTop (𝓝 (fixation f β N Δ)) := by
  have hle : ∀ i ≤ N, 0 ≤ upStep f β N Δ i ∧ 0 ≤ downStep f β N Δ i ∧
      upStep f β N Δ i + downStep f β N Δ i ≤ 1 := by
    intro i hi
    obtain ⟨hp0, hp1⟩ := step_factor_mem (N := N) hi
    have h1 := hf (β * Δ i)
    have h2 := hf (-(β * Δ i))
    have h3 := hf1 (β * Δ i)
    have h4 := hf1 (-(β * Δ i))
    unfold upStep downStep
    refine ⟨by positivity, by positivity, ?_⟩
    nlinarith
  have hpos : ∀ m, 0 < m → m < N → 0 < upStep f β N Δ m ∧ 0 < downStep f β N Δ m := by
    intro m hm0 hmN
    have hp := step_factor_pos hm0 hmN
    exact ⟨mul_pos hp (hf _), mul_pos hp (hf _)⟩
  refine ⟨of_prob_mem_rowStochastic hle upStep_zero downStep_zero upStep_self downStep_self,
    of_prob_zero_zero upStep_zero downStep_zero, of_prob_last_last upStep_self downStep_self, ?_⟩
  have h := tendsto_pow_apply_last hN hle hpos upStep_zero downStep_zero upStep_self downStep_self
    ⟨1, by omega⟩
  simpa [scale_one, fixation] using h

/-! ### The reversed game -/

-- **The fixation formula of the other type.** For a positive imitation function and `N ≠ 0`,
-- a single resident-type mutant in a population of the mutant type, whose advantage with `k`
-- mutants is `-Δ (N - k)`, has fixation formula `ρ ∏_{j=1}^{N-1} f(-β Δ j) / f(β Δ j)`.
theorem fixation_reverse (hf : ∀ x, 0 < f x) (hN : N ≠ 0) :
    fixation f β N (fun k => -Δ (N - k)) =
      fixation f β N Δ * ∏ j ∈ Ico 1 N, f (-(β * Δ j)) / f (β * Δ j) := by
  set r : ℕ → ℝ := fun t => f (-(β * Δ t)) / f (β * Δ t) with hr
  have hrpos : ∀ t, 0 < r t := fun t => div_pos (hf _) (hf _)
  set P : ℕ → ℝ := fun k => ∏ m ∈ range k, r (m + 1) with hP
  have hPpos : ∀ k, 0 < P k := fun k => prod_pos fun m _ => hrpos _
  -- the reversed ratio products
  have hrev : ∀ k < N, (∏ m ∈ range k, f (-(β * -Δ (N - (m + 1)))) / f (β * -Δ (N - (m + 1)))) =
      P (N - 1 - k) / P (N - 1) := by
    intro k hk
    have hsplit : P (N - 1) = P (N - 1 - k) * ∏ x ∈ range k, r (N - 1 - k + x + 1) := by
      simp only [hP]
      rw [← prod_range_add (fun m => r (m + 1)) (N - 1 - k) k, Nat.sub_add_cancel (by omega)]
    have hterm : ∀ m ∈ range k, f (-(β * -Δ (N - (m + 1)))) / f (β * -Δ (N - (m + 1))) =
        (r (N - 1 - k + (k - 1 - m) + 1))⁻¹ := by
      intro m hm
      rw [mem_range] at hm
      have hidx : N - 1 - k + (k - 1 - m) + 1 = N - (m + 1) := by omega
      rw [hidx, hr]
      simp only [mul_neg, neg_neg, inv_div]
    rw [prod_congr rfl hterm,
      prod_range_reflect (fun j => (r (N - 1 - k + j + 1))⁻¹) k, prod_inv_distrib, hsplit]
    have hQ : 0 < ∏ x ∈ range k, r (N - 1 - k + x + 1) := prod_pos fun x _ => hrpos _
    have hPk := hPpos (N - 1 - k)
    field_simp
  have hsum : (∑ k ∈ range N, ∏ m ∈ range k,
      f (-(β * -Δ (N - (m + 1)))) / f (β * -Δ (N - (m + 1)))) =
        (∑ k ∈ range N, P k) / P (N - 1) := by
    rw [sum_congr rfl fun k hk => hrev k (mem_range.1 hk), ← sum_div]
    congr 1
    exact sum_range_reflect P N
  have hprod : ∏ j ∈ Ico 1 N, f (-(β * Δ j)) / f (β * Δ j) = P (N - 1) := by
    rw [prod_Ico_eq_prod_range]
    exact prod_congr rfl fun m _ => by rw [add_comm]
  have hS' : (∑ k ∈ range N, ∏ m ∈ range k, f (-(β * Δ (m + 1))) / f (β * Δ (m + 1))) =
      ∑ k ∈ range N, P k := rfl
  rw [fixation_eq, fixation_eq, hsum, hprod, hS']
  have hS : 0 < ∑ k ∈ range N, P k := lt_of_lt_of_le one_pos (one_le_sum_prod hf hN)
  have := hPpos (N - 1)
  field_simp

/-! ### The embedded chain on the monomorphic states -/

section Embedded

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Embedded chain on the monomorphic states.** For a finite set `ι` of `d` strategies, a
mutation probability `μ` and numbers `ρ i j`, the matrix `M` on `ι` with
`M(j, i) = (μ / d) ρ i j` for `i ≠ j` and `M(j, j) = 1 - (μ / d) ∑_{i ≠ j} ρ i j`. Its row `j` is
the state where all individuals play `j`, and `ρ i j` is read as the fixation probability of a
single `i` mutant in a resident `j` population. The definition accepts any real `μ` and `ρ`, and
does not read the diagonal `ρ j j`.

Source: B. Wu, J. García, C. Hauert and A. Traulsen, "Extrapolating weak selection in
evolutionary games", PLoS Comput. Biol. 9 (2013) e1003381, Supporting Information, Section 2,
Eq. (2), with the uniform mutation kernel; their `φ j i` is `ρ i j` here. -/
noncomputable def embeddedChain (μ : ℝ) (ρ : ι → ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun j i =>
    if i = j then 1 - μ / Fintype.card ι * ∑ k ∈ univ.erase j, ρ k j
    else μ / Fintype.card ι * ρ i j

/-- **Unique stationary distribution of the embedded chain on the monomorphic states.** Let `ι`
be a nonempty finite set of strategies, `0 < μ ≤ 1`, and `ρ i j` numbers with `0 < ρ i j ≤ 1`
for `i ≠ j`. Then
`embeddedChain μ ρ` is a stochastic matrix with exactly one stationary distribution: one vector
`x` with `x ≥ 0`, `∑ i, x i = 1` and `x ᵥ* embeddedChain μ ρ = x`.

Source: B. Wu, J. García, C. Hauert and A. Traulsen, "Extrapolating weak selection in
evolutionary games", PLoS Comput. Biol. 9 (2013) e1003381, Methods (uniqueness of the stationary
distribution when all transitions between states are possible); here from
`MathlibExt.Probability.AbelResolvent.existsUnique_stationary_of_reachable`. -/
theorem existsUnique_stationary_embeddedChain [Nonempty ι] {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    {ρ : ι → ι → ℝ} (hρ : ∀ i j, i ≠ j → 0 < ρ i j ∧ ρ i j ≤ 1) :
    embeddedChain μ ρ ∈ rowStochastic ℝ ι ∧
      ∃! x : ι → ℝ, (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1 ∧ x ᵥ* embeddedChain μ ρ = x := by
  have hd : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hc0 : 0 < μ / Fintype.card ι := div_pos hμ0 hd
  have hrow : ∀ j, ∑ k ∈ univ.erase j, ρ k j ≤ Fintype.card ι := by
    intro j
    calc ∑ k ∈ univ.erase j, ρ k j ≤ #(univ.erase j) • (1 : ℝ) :=
          sum_le_card_nsmul _ _ _ fun k hk => (hρ k j (ne_of_mem_erase hk)).2
      _ ≤ Fintype.card ι := by
          rw [nsmul_eq_mul, mul_one, card_erase_of_mem (mem_univ j), card_univ]
          exact_mod_cast Nat.sub_le _ _
  have hP : embeddedChain μ ρ ∈ rowStochastic ℝ ι := by
    rw [mem_rowStochastic_iff_sum]
    refine ⟨fun j i => ?_, fun j => ?_⟩
    · by_cases hij : i = j
      · subst hij
        simp only [embeddedChain, of_apply, ite_true]
        have h1 : μ / Fintype.card ι * ∑ k ∈ univ.erase i, ρ k i ≤ 1 := by
          calc μ / Fintype.card ι * ∑ k ∈ univ.erase i, ρ k i
              ≤ μ / Fintype.card ι * Fintype.card ι :=
                mul_le_mul_of_nonneg_left (hrow i) hc0.le
            _ = μ := by field_simp
            _ ≤ 1 := hμ1
        linarith
      · simp only [embeddedChain, of_apply, hij, ite_false]
        exact mul_nonneg hc0.le (hρ i j hij).1.le
    · rw [← add_sum_erase _ _ (mem_univ j)]
      have hoff : ∀ i ∈ univ.erase j, embeddedChain μ ρ j i = μ / Fintype.card ι * ρ i j :=
        fun i hi => by simp [embeddedChain, ne_of_mem_erase hi]
      rw [sum_congr rfl hoff, ← mul_sum]
      simp [embeddedChain]
  refine ⟨hP, ?_⟩
  obtain ⟨r⟩ := ‹Nonempty ι›
  refine MathlibExt.Probability.AbelResolvent.existsUnique_stationary_of_reachable hP
    (r := r) fun i => ?_
  by_cases hir : i = r
  · subst hir
    exact ⟨0, by simp⟩
  · refine ⟨1, ?_⟩
    rw [pow_one]
    simp only [embeddedChain, of_apply, Ne.symm hir, ite_false]
    exact mul_pos hc0 (hρ r i (Ne.symm hir)).1

-- **Equal fixation formulas give the uniform distribution.** If `ρ i j = c` for all `i ≠ j`,
-- the uniform distribution `x i = 1 / d` is stationary for `embeddedChain μ ρ`.
theorem uniform_vecMul_embeddedChain {μ c : ℝ} {ρ : ι → ι → ℝ}
    (hρ : ∀ i j, i ≠ j → ρ i j = c) :
    (fun _ => (Fintype.card ι : ℝ)⁻¹) ᵥ* embeddedChain μ ρ = fun _ => (Fintype.card ι : ℝ)⁻¹ := by
  funext i
  simp only [vecMul, dotProduct]
  rw [← mul_sum, ← add_sum_erase _ _ (mem_univ i)]
  have hoff : ∀ j ∈ univ.erase i, embeddedChain μ ρ j i = μ / Fintype.card ι * c := by
    intro j hj
    have hij : i ≠ j := (ne_of_mem_erase hj).symm
    simp [embeddedChain, hij, hρ i j hij]
  have hdiag : ∑ k ∈ univ.erase i, ρ k i = ∑ k ∈ univ.erase i, c :=
    sum_congr rfl fun k hk => hρ k i (ne_of_mem_erase hk)
  rw [sum_congr rfl hoff]
  simp only [embeddedChain, of_apply, ite_true, hdiag, sum_const, nsmul_eq_mul]
  ring

end Embedded

-- The entries of the embedded chain of two strategies.
private theorem embeddedChain_two (μ : ℝ) (ρ : Fin 2 → Fin 2 → ℝ) :
    embeddedChain μ ρ 0 0 = 1 - μ / 2 * ρ 1 0 ∧ embeddedChain μ ρ 1 0 = μ / 2 * ρ 0 1 ∧
      embeddedChain μ ρ 0 1 = μ / 2 * ρ 1 0 ∧ embeddedChain μ ρ 1 1 = 1 - μ / 2 * ρ 0 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [embeddedChain]

-- The stationary distributions of the embedded chain of two strategies.
private theorem stationary_two {μ : ℝ} (hμ : μ ≠ 0) {ρ : Fin 2 → Fin 2 → ℝ}
    (hρ : ρ 0 1 + ρ 1 0 ≠ 0) {x : Fin 2 → ℝ} (hx1 : ∑ i, x i = 1)
    (hx : x ᵥ* embeddedChain μ ρ = x) :
    x = ![ρ 0 1 / (ρ 0 1 + ρ 1 0), ρ 1 0 / (ρ 0 1 + ρ 1 0)] := by
  obtain ⟨h00, h10, -, -⟩ := embeddedChain_two μ ρ
  have h0 := congrFun hx 0
  simp only [vecMul, dotProduct, Fin.sum_univ_two, h00, h10] at h0
  rw [Fin.sum_univ_two] at hx1
  have hbal : x 1 * ρ 0 1 = x 0 * ρ 1 0 := by
    have : μ / 2 * (x 1 * ρ 0 1 - x 0 * ρ 1 0) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h (div_ne_zero hμ two_ne_zero)
    · linarith
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
    rw [eq_div_iff hρ]
    linear_combination ρ 0 1 * hx1 - hbal
  · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [eq_div_iff hρ]
    linear_combination ρ 1 0 * hx1 + hbal

/-! ### Two strategies -/

-- The fixation formulas of a two-strategy game, on the strategies `0` (strategy 1) and `1`
-- (strategy 2): `ρ 0 1 = ρ₁₂ = fixation f β N Δπ` for a single strategy-1 mutant, whose advantage
-- with `k` mutants is `Δπ(k) = π₁(k) - π₂(k)`, and `ρ 1 0 = ρ₂₁ = fixation f β N (k ↦ -Δπ(N - k))`
-- for a single strategy-2 mutant, whose advantage with `k` mutants is `-Δπ(N - k)`; `ρ i i = 0`,
-- which `embeddedChain` does not read.
noncomputable def twoStrategyFixation (f : ℝ → ℝ) (β : ℝ) (N : ℕ) (Δπ : ℕ → ℝ) :
    Fin 2 → Fin 2 → ℝ :=
  ![![0, fixation f β N Δπ], ![fixation f β N (fun k => -Δπ (N - k)), 0]]

-- **Two strategies.** For a positive imitation function and `N ≠ 0`: the ratio formula
-- `ρ₁₂ / ρ₂₁ = ∏_{j=1}^{N-1} f(β Δπ j) / f(-β Δπ j)` and its logarithm; for `0 < μ ≤ 1`, the
-- embedded chain has exactly one stationary distribution, `(ρ₁₂, ρ₂₁) / (ρ₁₂ + ρ₂₁)`, and
-- strategy 1 is the more abundant iff `ρ₁₂ > ρ₂₁`.
private theorem two_strategy (hf : ∀ x, 0 < f x) (hN : N ≠ 0) (Δπ : ℕ → ℝ) (β : ℝ) {μ : ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) :
    fixation f β N Δπ / fixation f β N (fun k => -Δπ (N - k)) =
        ∏ j ∈ Ico 1 N, f (β * Δπ j) / f (-(β * Δπ j)) ∧
      Real.log (fixation f β N Δπ / fixation f β N (fun k => -Δπ (N - k))) =
        ∑ j ∈ Ico 1 N, Real.log (f (β * Δπ j) / f (-(β * Δπ j))) ∧
      (∃! x : Fin 2 → ℝ, (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1 ∧
        x ᵥ* embeddedChain μ (twoStrategyFixation f β N Δπ) = x) ∧
      ∀ x : Fin 2 → ℝ, (∀ i, 0 ≤ x i) → ∑ i, x i = 1 →
        x ᵥ* embeddedChain μ (twoStrategyFixation f β N Δπ) = x →
        x 0 = fixation f β N Δπ /
            (fixation f β N Δπ + fixation f β N (fun k => -Δπ (N - k))) ∧
          x 1 = fixation f β N (fun k => -Δπ (N - k)) /
            (fixation f β N Δπ + fixation f β N (fun k => -Δπ (N - k))) ∧
          (x 1 < x 0 ↔ fixation f β N (fun k => -Δπ (N - k)) < fixation f β N Δπ) := by
  set ρ₁₂ := fixation f β N Δπ with h₁₂
  set ρ₂₁ := fixation f β N (fun k => -Δπ (N - k)) with h₂₁
  have hp₁₂ : 0 < ρ₁₂ := fixation_pos hf hN
  have hp₂₁ : 0 < ρ₂₁ := fixation_pos hf hN
  have hratio : ρ₁₂ / ρ₂₁ = ∏ j ∈ Ico 1 N, f (β * Δπ j) / f (-(β * Δπ j)) := by
    have hprod : 0 < ∏ j ∈ Ico 1 N, f (-(β * Δπ j)) / f (β * Δπ j) :=
      prod_pos fun j _ => div_pos (hf _) (hf _)
    rw [h₂₁, fixation_reverse hf hN, ← h₁₂, div_mul_cancel_left₀ hp₁₂.ne', ← prod_inv_distrib]
    exact prod_congr rfl fun j _ => inv_div _ _
  have hρ01 : twoStrategyFixation f β N Δπ 0 1 = ρ₁₂ := by simp [twoStrategyFixation, h₁₂]
  have hρ10 : twoStrategyFixation f β N Δπ 1 0 = ρ₂₁ := by simp [twoStrategyFixation, h₂₁]
  have hρ : ∀ i j : Fin 2, i ≠ j →
      0 < twoStrategyFixation f β N Δπ i j ∧ twoStrategyFixation f β N Δπ i j ≤ 1 := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact hρ01 ▸ ⟨hp₁₂, fixation_le_one hf hN⟩
    · exact hρ10 ▸ ⟨hp₂₁, fixation_le_one hf hN⟩
    · exact absurd rfl hij
  refine ⟨hratio, ?_, (existsUnique_stationary_embeddedChain hμ0 hμ1 hρ).2, ?_⟩
  · rw [hratio, Real.log_prod]
    exact fun j _ => (div_pos (hf _) (hf _)).ne'
  · intro x _ hx1 hx
    have hx' := stationary_two hμ0.ne' (by rw [hρ01, hρ10]; positivity) hx1 hx
    rw [hρ01, hρ10] at hx'
    have hx0 : x 0 = ρ₁₂ / (ρ₁₂ + ρ₂₁) := by rw [hx']; simp
    have hx1' : x 1 = ρ₂₁ / (ρ₁₂ + ρ₂₁) := by rw [hx']; simp
    refine ⟨hx0, hx1', ?_⟩
    rw [hx0, hx1']
    exact div_lt_div_iff_of_pos_right (by positivity)

/-! ### The Fermi imitation function -/

/-- **Two-strategy abundance ranking in the pairwise comparison process, and the Fermi rule.** Let
`N ≠ 0` be the population size, `Δπ(j) = π₁(j) - π₂(j)` the payoff difference of a two-strategy
game when `j` individuals play strategy 1, any real sequence (such as the payoff differences
`groupAdvantage` of a group game and `matrixAdvantage` of a matrix game), and `0 < μ ≤ 1` the
mutation probability. Write `ρ₁₂ = fixation f β N Δπ` and `ρ₂₁ = fixation f β N (k ↦ -Δπ(N - k))`
for the fixation formulas of a single strategy-1 and a single strategy-2 mutant,
`Σ = ∑_{j=1}^{N-1} Δπ(j)`, and `M = embeddedChain μ ρ` for the embedded chain with
`ρ 0 1 = ρ₁₂` and `ρ 1 0 = ρ₂₁`, the strategies `0` and `1` being strategies 1 and 2.

1. For every imitation function `f` with `f(x) > 0` for every `x` and every selection intensity
   `β`: `ρ₁₂ / ρ₂₁ = ∏_{j=1}^{N-1} f(β Δπ(j)) / f(-β Δπ(j))`, so
   `log(ρ₁₂ / ρ₂₁) = ∑_{j=1}^{N-1} log(f(β Δπ(j)) / f(-β Δπ(j)))`; `M` has exactly one
   stationary distribution `x`, it is `x = (ρ₁₂, ρ₂₁) / (ρ₁₂ + ρ₂₁)`, and strategy 1 is the more
   abundant, `x 0 > x 1`, iff `ρ₁₂ > ρ₂₁`.
2. The Fermi function `f = Real.sigmoid`, `f(x) = 1 / (1 + e^{-x})`, has `f(x) / f(-x) = e^x`.
   For it and every `β`, `ρ₁₂ / ρ₂₁ = exp(β Σ)`, and the stationary distribution is
   `x = (f(β Σ), f(-β Σ))`. So for every `β > 0`, strategy 1 is the more abundant iff `Σ > 0`,
   the two are equally abundant iff `Σ = 0`, and strategy 2 is the more abundant iff `Σ < 0`:
   the ranking is the same at every selection intensity `β > 0`. The difference
   `f(β Σ) - f(-β Σ)` of the two abundances has derivative `Σ / 2` at `β = 0`.

Wu, García, Hauert and Traulsen take `f(x)` to be a probability for every real `x` (Results,
first paragraph) with `f'(x) > 0` for every `x` (Methods), and rank strategies under weak
selection by the derivatives of their abundances at `β = 0` (Methods).

Source: B. Wu, J. García, C. Hauert and A. Traulsen, "Extrapolating weak selection in
evolutionary games", PLoS Comput. Biol. 9 (2013) e1003381, Results, "Games with two strategies",
Methods, and Supporting Information, Section 3, Eqs. (5) and (6) and property (i). -/
theorem fermi_rank_invariance (hN : N ≠ 0) (Δπ : ℕ → ℝ) {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) :
    (∀ f : ℝ → ℝ, (∀ x, 0 < f x) → ∀ β : ℝ,
      fixation f β N Δπ / fixation f β N (fun k => -Δπ (N - k)) =
          ∏ j ∈ Ico 1 N, f (β * Δπ j) / f (-(β * Δπ j)) ∧
        Real.log (fixation f β N Δπ / fixation f β N (fun k => -Δπ (N - k))) =
          ∑ j ∈ Ico 1 N, Real.log (f (β * Δπ j) / f (-(β * Δπ j))) ∧
        (∃! x : Fin 2 → ℝ, (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1 ∧
          x ᵥ* embeddedChain μ (twoStrategyFixation f β N Δπ) = x) ∧
        ∀ x : Fin 2 → ℝ, (∀ i, 0 ≤ x i) → ∑ i, x i = 1 →
          x ᵥ* embeddedChain μ (twoStrategyFixation f β N Δπ) = x →
          x 0 = fixation f β N Δπ /
              (fixation f β N Δπ + fixation f β N (fun k => -Δπ (N - k))) ∧
            x 1 = fixation f β N (fun k => -Δπ (N - k)) /
              (fixation f β N Δπ + fixation f β N (fun k => -Δπ (N - k))) ∧
            (x 1 < x 0 ↔ fixation f β N (fun k => -Δπ (N - k)) < fixation f β N Δπ)) ∧
      (∀ x, Real.sigmoid x / Real.sigmoid (-x) = Real.exp x) ∧
      HasDerivAt (fun β : ℝ => Real.sigmoid (β * ∑ j ∈ Ico 1 N, Δπ j) -
        Real.sigmoid (-(β * ∑ j ∈ Ico 1 N, Δπ j))) ((∑ j ∈ Ico 1 N, Δπ j) / 2) 0 ∧
      ∀ β : ℝ,
        fixation Real.sigmoid β N Δπ / fixation Real.sigmoid β N (fun k => -Δπ (N - k)) =
            Real.exp (β * ∑ j ∈ Ico 1 N, Δπ j) ∧
          ∀ x : Fin 2 → ℝ, (∀ i, 0 ≤ x i) → ∑ i, x i = 1 →
            x ᵥ* embeddedChain μ (twoStrategyFixation Real.sigmoid β N Δπ) = x →
            x 0 = Real.sigmoid (β * ∑ j ∈ Ico 1 N, Δπ j) ∧
              x 1 = Real.sigmoid (-(β * ∑ j ∈ Ico 1 N, Δπ j)) ∧
              (0 < β → ((x 1 < x 0 ↔ 0 < ∑ j ∈ Ico 1 N, Δπ j) ∧
                (x 0 = x 1 ↔ ∑ j ∈ Ico 1 N, Δπ j = 0) ∧
                (x 0 < x 1 ↔ ∑ j ∈ Ico 1 N, Δπ j < 0))) := by
  refine ⟨fun f hf β => two_strategy hf hN Δπ β hμ0 hμ1, Real.sigmoid_div_sigmoid_neg, ?_,
    fun β => ?_⟩
  · -- the derivative at `β = 0` of `β ↦ f(β c)` is `f'(0) c = c / 4`
    have hd : ∀ c : ℝ, HasDerivAt (fun β : ℝ => Real.sigmoid (β * c)) (c / 4) 0 := by
      intro c
      have h := (Real.hasDerivAt_sigmoid (0 * c)).comp (0 : ℝ)
        ((hasDerivAt_id (0 : ℝ)).mul_const c)
      convert h using 1
      · rfl
      · rw [zero_mul, Real.sigmoid_zero]
        ring
    convert (hd (∑ j ∈ Ico 1 N, Δπ j)).sub (hd (-∑ j ∈ Ico 1 N, Δπ j)) using 1
    · funext β
      simp [mul_neg]
    · ring
  obtain ⟨hratio, -, -, hstat⟩ := two_strategy Real.sigmoid_pos hN Δπ β hμ0 hμ1
  set S := ∑ j ∈ Ico 1 N, Δπ j with hS
  have hexp : fixation Real.sigmoid β N Δπ / fixation Real.sigmoid β N (fun k => -Δπ (N - k)) =
      Real.exp (β * S) := by
    rw [hratio, hS, mul_sum, Real.exp_sum]
    exact prod_congr rfl fun j _ => Real.sigmoid_div_sigmoid_neg _
  refine ⟨hexp, fun x hx0 hx1 hx => ?_⟩
  obtain ⟨hx0', hx1', -⟩ := hstat x hx0 hx1 hx
  set ρ₁₂ := fixation Real.sigmoid β N Δπ
  set ρ₂₁ := fixation Real.sigmoid β N (fun k => -Δπ (N - k))
  have hp₁₂ : 0 < ρ₁₂ := fixation_pos Real.sigmoid_pos hN
  have hp₂₁ : 0 < ρ₂₁ := fixation_pos Real.sigmoid_pos hN
  have he := Real.exp_pos (β * S)
  have h₂₁ : ρ₂₁ = ρ₁₂ / Real.exp (β * S) := by
    rw [← hexp]
    field_simp
  have hf0 : x 0 = Real.sigmoid (β * S) := by
    rw [hx0', h₂₁, Real.sigmoid_def, Real.exp_neg]
    field_simp
  have hf1 : x 1 = Real.sigmoid (-(β * S)) := by
    rw [hx1', h₂₁, Real.sigmoid_def, neg_neg]
    field_simp
    ring
  refine ⟨hf0, hf1, fun hβ => ?_⟩
  rw [hf0, hf1]
  refine ⟨?_, ?_, ?_⟩
  · rw [Real.sigmoid_strictMono.lt_iff_lt]
    exact ⟨fun h => pos_of_mul_pos_right (by linarith : 0 < β * S) hβ.le,
      fun h => by nlinarith [mul_pos hβ h]⟩
  · rw [Real.sigmoid_strictMono.injective.eq_iff]
    constructor
    · intro h
      have : β * S = 0 := by linarith
      rcases mul_eq_zero.1 this with h' | h'
      · exact absurd h' hβ.ne'
      · exact h'
    · intro h
      rw [h, mul_zero, neg_zero]
  · rw [Real.sigmoid_strictMono.lt_iff_lt]
    exact ⟨fun h => neg_of_mul_neg_right (by linarith : β * S < 0) hβ.le,
      fun h => by nlinarith [mul_neg_of_pos_of_neg hβ h]⟩

/-! ### Payoff differences of games -/

/-- **Payoff difference of a two-strategy group game.** In a population of `N` individuals, `j`
of which play strategy 1, groups of `d` players form, and a player of strategy 1 (2) whose
`d - 1` co-players include `k` of strategy 1 gets `a k` (`b k`). The `d - 1` co-players of a
focal individual are drawn without replacement from the other `N - 1` individuals, and the
payoff difference is `Δπ(j) = π₁(j) - π₂(j)` with
`π₁(j) = ∑_{k=0}^{d-1} h(k; N - 1, j - 1, d - 1) a k` and
`π₂(j) = ∑_{k=0}^{d-1} h(k; N - 1, j, d - 1) b k`, where
`h(k; M, K, n) = C(K, k) C(M - K, n - k) / C(M, n)` is `hypergeometricReal M K n k`.
Subtraction of natural numbers is truncated, so `j - 1 = 0` at `j = 0`.

Source: C. S. Gokhale and A. Traulsen, "Evolutionary games in the multiverse", Proc. Natl.
Acad. Sci. USA 107 (2010) 5500–5504, Model and Results (the payoffs by the number of co-players
playing the first strategy, and their hypergeometric sampling in finite populations; the
parameters of the hypergeometric law are written out here), whose notation Wu, García, Hauert
and Traulsen follow (PLoS Comput. Biol. 9 (2013) e1003381, Methods and Figure 2). -/
noncomputable def groupAdvantage (N d : ℕ) (a b : Fin d → ℝ) (j : ℕ) : ℝ :=
  ∑ k : Fin d, hypergeometricReal (N - 1) (j - 1) (d - 1) k * a k -
    ∑ k : Fin d, hypergeometricReal (N - 1) j (d - 1) k * b k

/-- **Payoff difference of two strategies of a matrix game.** For a payoff matrix `A` on a
finite set of strategies, `A i j` the payoff of an `i` player against a `j` player, in a
population of `N` individuals, `k` of which play `i` and `N - k` play `j`, each meeting every
other individual once: `Δ(k) = π_i(k) - π_j(k)` with
`π_i(k) = (A i i (k - 1) + A i j (N - k)) / (N - 1)` and
`π_j(k) = (A j i k + A j j (N - k - 1)) / (N - 1)`, with `x / 0` read as `0`. These payoffs are
the fitnesses `MoranGameGraphShapes.fitA N (A i i) (A i j) 1` and
`MoranGameGraphShapes.fitB N (A j i) (A j j) 1` of the two-strategy Moran game at selection
intensity `1`, where fitness is payoff.

Source: B. Wu, J. García, C. Hauert and A. Traulsen, "Extrapolating weak selection in
evolutionary games", PLoS Comput. Biol. 9 (2013) e1003381, Supporting Information, Section 1
(the payoffs `π₁(k)`, `π₂(k)` of a `2 × 2` game and their difference, Eq. (1)). -/
noncomputable def matrixAdvantage {ι : Type*} (A : Matrix ι ι ℝ) (N : ℕ) (i j : ι) (k : ℕ) : ℝ :=
  MoranGameGraphShapes.fitA N (A i i) (A i j) 1 k - MoranGameGraphShapes.fitB N (A j i) (A j j) 1 k

-- **Groups of two players play the pairwise game.** For `0 < j < N`, the payoff difference of
-- the two-player group game with payoffs `a` and `b` is that of the matrix game with payoff
-- matrix `!![a 1, a 0; b 1, b 0]`, whose rows and columns are strategies 1 and 2.
theorem groupAdvantage_two {N j : ℕ} (hj0 : 0 < j) (hjN : j < N) (a b : Fin 2 → ℝ) :
    groupAdvantage N 2 a b j = matrixAdvantage !![a 1, a 0; b 1, b 0] N 0 1 j := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have hM : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have h1 : ((M - i : ℕ) : ℝ) = M - i := Nat.cast_sub (show i ≤ M by omega)
  have h2 : ((M - (i + 1) : ℕ) : ℝ) = M - (i + 1) := by
    rw [Nat.cast_sub (show i + 1 ≤ M by omega)]
    push_cast
    ring
  simp only [groupAdvantage, matrixAdvantage, MoranGameGraphShapes.fitA,
    MoranGameGraphShapes.fitB, Fin.sum_univ_two, hypergeometricReal, Nat.add_sub_cancel,
    Fin.val_zero, Fin.val_one, Nat.choose_zero_right, Nat.sub_zero, Nat.sub_self, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
    Matrix.cons_val_fin_one]
  simp only [show (2 : ℕ) - 1 = 1 from rfl, Nat.choose_one_right, zero_le_one, ite_true, h1, h2]
  push_cast
  simp only [add_sub_cancel_right]
  field_simp
  ring

-- **The embedded chain of a matrix game has exactly one stationary distribution.** For a
-- strictly increasing imitation function `f` with `f(x) → 0` as `x → -∞`, `N ≠ 0`,
-- `0 < μ ≤ 1`, a payoff matrix `A` on a nonempty finite set of strategies and every `β`, the
-- embedded chain with `ρ i j = fixation f β N (matrixAdvantage A N i j)` has exactly one
-- stationary distribution.
theorem existsUnique_stationary_matrix_game {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (hmono : StrictMono f) (hbot : Tendsto f atBot (𝓝 0)) (hN : N ≠ 0) {μ : ℝ} (hμ0 : 0 < μ)
    (hμ1 : μ ≤ 1) (A : Matrix ι ι ℝ) (β : ℝ) :
    ∃! x : ι → ℝ, (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1 ∧
      x ᵥ* embeddedChain μ (fun i j => fixation f β N (matrixAdvantage A N i j)) = x := by
  -- `f(x) > f(x - 1) ≥ 0`, the limit at `-∞` bounding the increasing `f` from below
  have hf : ∀ x, 0 < f x := fun x =>
    (hmono.monotone.le_of_tendsto hbot (x - 1)).trans_lt (hmono (by linarith))
  exact (existsUnique_stationary_embeddedChain hμ0 hμ1 fun i j _ =>
    ⟨fixation_pos hf hN, fixation_le_one hf hN⟩).2

/-! ### Another imitation function -/

-- The derivative of `x ↦ x / (1 + |x|)` is `1 / (1 + |x|)²`, at `0` too: away from `0` the
-- function is `x / (1 - x)` or `x / (1 + x)` near the point, and at `0` the derivative extends
-- continuously.
private theorem hasDerivAt_div_one_add_abs (y : ℝ) :
    HasDerivAt (fun x : ℝ => x / (1 + |x|)) (1 / (1 + |y|) ^ 2) y := by
  have hden : ∀ x : ℝ, 0 < 1 + |x| := fun x => by positivity
  have hne : ∀ y : ℝ, y ≠ 0 →
      HasDerivAt (fun x : ℝ => x / (1 + |x|)) (1 / (1 + |y|) ^ 2) y := by
    intro y hy
    rcases lt_or_gt_of_ne hy with hy | hy
    · have h := (hasDerivAt_id y).div ((hasDerivAt_const y (1 : ℝ)).sub (hasDerivAt_id y))
        (show (1 : ℝ) - id y ≠ 0 by simp; linarith)
      have heq : (fun x : ℝ => x / (1 + |x|)) =ᶠ[𝓝 y] fun x => id x / (1 - id x) := by
        filter_upwards [eventually_lt_nhds hy] with x hx
        rw [abs_of_neg hx]
        simp [sub_eq_add_neg]
      convert h.congr_of_eventuallyEq heq using 1
      rw [abs_of_neg hy, show (1 : ℝ) + -y = 1 - y by ring]
      simp only [Pi.sub_apply, id]
      congr 1
      ring
    · have h := (hasDerivAt_id y).div ((hasDerivAt_const y (1 : ℝ)).add (hasDerivAt_id y))
        (show (1 : ℝ) + id y ≠ 0 by simp; linarith)
      have heq : (fun x : ℝ => x / (1 + |x|)) =ᶠ[𝓝 y] fun x => id x / (1 + id x) := by
        filter_upwards [eventually_gt_nhds hy] with x hx
        rw [abs_of_pos hx]
        simp
      convert h.congr_of_eventuallyEq heq using 1
      rw [abs_of_pos hy]
      simp only [Pi.add_apply, id]
      have : (0 : ℝ) < 1 + y := by linarith
      field_simp
      ring
  rcases eq_or_ne y 0 with rfl | hy
  · refine hasDerivAt_of_hasDerivAt_of_ne (fun z hz => hne z hz) ?_ ?_
    · exact (continuous_id.div (continuous_const.add continuous_abs)
        fun x => (hden x).ne').continuousAt
    · exact (continuous_const.div ((continuous_const.add continuous_abs).pow 2)
        fun x => (pow_pos (hden x) 2).ne').continuousAt
  · exact hne y hy

/-- **Rank change with the selection intensity under the softsign imitation function.** Let
`f(x) = (1 + x / (1 + |x|)) / 2` and `0 < μ ≤ 1`. Then `f` is strictly increasing, takes
values in `(0, 1)`, tends to `0` as `x → -∞` and to `1` as `x → ∞`, is continuously
differentiable with `f'(x) = 1 / (2 (1 + |x|)²) > 0`, and `f(x) / f(-x)` is not `e^{c x}` for
any real `c`. In the three-player game with payoffs `a = (-1, -1, 11)` for strategy 1 and
`b = (0, 0, 0)` for strategy 2, by the number `0`, `1`, `2` of co-players of strategy 1, played
in a population of `N = 4`, the payoff differences `Δπ = groupAdvantage 4 3 a b` are
`Δπ(1) = Δπ(2) = -1` and `Δπ(3) = 3`. For every `β > 0`, with `ρ₁₂ = fixation f β 4 Δπ` and
`ρ₂₁ = fixation f β 4 (k ↦ -Δπ(4 - k))`, `ρ₁₂ / ρ₂₁ = (1 + 6β) / (1 + 2β)²`, and for every
stationary distribution `x` of the embedded chain `embeddedChain μ ρ` with `ρ 0 1 = ρ₁₂` and
`ρ 1 0 = ρ₂₁`:

1. if `β < 1/2`, then `log(ρ₁₂ / ρ₂₁) > 0` and strategy 1 is the more abundant, `x 0 > x 1`;
2. if `β > 1/2`, then `log(ρ₁₂ / ρ₂₁) < 0` and strategy 2 is the more abundant, `x 1 > x 0`.

So the sign of `log(ρ₁₂ / ρ₂₁)` changes with `β`, and the ranking at small `β` differs from that
at large `β`. Wu, García, Hauert and Traulsen take an imitation function `g(x)` to be a
probability for every real `x`, with `g'(x) > 0` for every `x`, continuously differentiable, and
with limits `0` at `-∞` and `1` at `∞` (Results, first paragraph, and Methods). Their example is
the rescaled error function `(1 + erf x) / 2`, with a three-player game in a population of `100`
(Figure 2).

Source: B. Wu, J. García, C. Hauert and A. Traulsen, "Extrapolating weak selection in
evolutionary games", PLoS Comput. Biol. 9 (2013) e1003381, Results, "Games with two strategies",
Figure 2, Methods, and Supporting Information, Section 3, for the error function; the imitation
function, the game and the computation here are derived here. -/
theorem rank_change_softsign (f : ℝ → ℝ) (hf : f = fun x => (1 + x / (1 + |x|)) / 2) {μ : ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) :
    StrictMono f ∧ (∀ x, 0 < f x ∧ f x < 1) ∧ Tendsto f atBot (𝓝 0) ∧
      Tendsto f atTop (𝓝 1) ∧ (∀ x, HasDerivAt f (1 / (2 * (1 + |x|) ^ 2)) x) ∧
      (∀ x, 0 < deriv f x) ∧ ContDiff ℝ 1 f ∧
      (¬ ∃ c : ℝ, ∀ x, f x / f (-x) = Real.exp (c * x)) ∧
      groupAdvantage 4 3 ![-1, -1, 11] ![0, 0, 0] 1 = -1 ∧
      groupAdvantage 4 3 ![-1, -1, 11] ![0, 0, 0] 2 = -1 ∧
      groupAdvantage 4 3 ![-1, -1, 11] ![0, 0, 0] 3 = 3 ∧
      ∀ β : ℝ, 0 < β →
        fixation f β 4 (groupAdvantage 4 3 ![-1, -1, 11] ![0, 0, 0]) /
            fixation f β 4 (fun k => -groupAdvantage 4 3 ![-1, -1, 11] ![0, 0, 0] (4 - k)) =
          (1 + 6 * β) / (1 + 2 * β) ^ 2 ∧
        (β < 1 / 2 → 0 < Real.log (fixation f β 4 (groupAdvantage 4 3 ![-1, -1, 11] ![0, 0, 0]) /
          fixation f β 4 (fun k => -groupAdvantage 4 3 ![-1, -1, 11] ![0, 0, 0] (4 - k)))) ∧
        (1 / 2 < β → Real.log (fixation f β 4 (groupAdvantage 4 3 ![-1, -1, 11] ![0, 0, 0]) /
          fixation f β 4 (fun k => -groupAdvantage 4 3 ![-1, -1, 11] ![0, 0, 0] (4 - k))) < 0) ∧
        ∀ x : Fin 2 → ℝ, (∀ i, 0 ≤ x i) → ∑ i, x i = 1 →
          x ᵥ* embeddedChain μ
            (twoStrategyFixation f β 4 (groupAdvantage 4 3 ![-1, -1, 11] ![0, 0, 0])) = x →
          (β < 1 / 2 → x 1 < x 0) ∧ (1 / 2 < β → x 0 < x 1) := by
  subst hf
  have hden : ∀ x : ℝ, 0 < 1 + |x| := fun x => by positivity
  have hmono : StrictMono fun x : ℝ => (1 + x / (1 + |x|)) / 2 := by
    intro x y hxy
    have : x / (1 + |x|) < y / (1 + |y|) := by
      rw [div_lt_div_iff₀ (hden x) (hden y)]
      rcases abs_cases x with ⟨hx, hx0⟩ | ⟨hx, hx0⟩ <;>
        rcases abs_cases y with ⟨hy, hy0⟩ | ⟨hy, hy0⟩ <;> rw [hx, hy] <;> nlinarith
    simp only
    linarith
  have hbounds : ∀ x : ℝ, 0 < (1 + x / (1 + |x|)) / 2 ∧ (1 + x / (1 + |x|)) / 2 < 1 := by
    intro x
    have h1 : -1 < x / (1 + |x|) := by
      rw [lt_div_iff₀ (hden x)]
      linarith [neg_abs_le x]
    have h2 : x / (1 + |x|) < 1 := by
      rw [div_lt_one (hden x)]
      linarith [le_abs_self x]
    constructor <;> linarith
  have hpos : ∀ x : ℝ, 0 < (fun x : ℝ => (1 + x / (1 + |x|)) / 2) x := fun x => (hbounds x).1
  have htop : Tendsto (fun x : ℝ => (1 + x / (1 + |x|)) / 2) atTop (𝓝 1) := by
    have h1 : Tendsto (fun x : ℝ => (1 + x)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ 1 tendsto_id)
    have h2 : Tendsto (fun x : ℝ => (1 + (1 - (1 + x)⁻¹)) / 2) atTop
        (𝓝 ((1 + (1 - 0)) / 2)) :=
      ((tendsto_const_nhds.sub h1).const_add 1).div_const 2
    rw [show ((1 : ℝ) + (1 - 0)) / 2 = 1 by norm_num] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    rw [abs_of_pos hx]
    have : (0 : ℝ) < 1 + x := by linarith
    field_simp
    ring
  have hbot : Tendsto (fun x : ℝ => (1 + x / (1 + |x|)) / 2) atBot (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => (1 + -x)⁻¹) atBot (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ 1 tendsto_neg_atBot_atTop)
    have h2 : Tendsto (fun x : ℝ => (1 + -x)⁻¹ / 2) atBot (𝓝 (0 / 2)) := h1.div_const 2
    rw [zero_div] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_lt_atBot 0] with x hx
    rw [abs_of_neg hx]
    have : (0 : ℝ) < 1 + -x := by linarith
    field_simp
    ring
  have hnotexp : ¬ ∃ c : ℝ, ∀ x, (fun x : ℝ => (1 + x / (1 + |x|)) / 2) x /
      (fun x : ℝ => (1 + x / (1 + |x|)) / 2) (-x) = Real.exp (c * x) := by
    rintro ⟨c, hc⟩
    have h1 := hc 1
    have h2 := hc 2
    norm_num at h1 h2
    have h22 : Real.exp (c * 2) = Real.exp c * Real.exp c := by
      rw [← Real.exp_add]
      ring_nf
    rw [h22, ← h1] at h2
    norm_num at h2
  have hΔ1 : groupAdvantage 4 3 ![-1, -1, 11] ![0, 0, 0] 1 = -1 := by
    simp [groupAdvantage, hypergeometricReal, Fin.sum_univ_three, Nat.choose]
  have hΔ2 : groupAdvantage 4 3 ![-1, -1, 11] ![0, 0, 0] 2 = -1 := by
    simp [groupAdvantage, hypergeometricReal, Fin.sum_univ_three, Nat.choose]
    norm_num
  have hΔ3 : groupAdvantage 4 3 ![-1, -1, 11] ![0, 0, 0] 3 = 3 := by
    simp [groupAdvantage, hypergeometricReal, Fin.sum_univ_three, Nat.choose]
    norm_num
  have hd : ∀ y : ℝ, HasDerivAt (fun x : ℝ => (1 + x / (1 + |x|)) / 2)
      (1 / (2 * (1 + |y|) ^ 2)) y := by
    intro y
    convert ((hasDerivAt_div_one_add_abs y).const_add 1).div_const 2 using 1
    field_simp
  have hderiv : deriv (fun x : ℝ => (1 + x / (1 + |x|)) / 2) =
      fun y => 1 / (2 * (1 + |y|) ^ 2) := funext fun y => (hd y).deriv
  have hC1 : ContDiff ℝ 1 fun x : ℝ => (1 + x / (1 + |x|)) / 2 := by
    rw [contDiff_one_iff_deriv, hderiv]
    exact ⟨fun y => (hd y).differentiableAt, continuous_const.div
      (continuous_const.mul ((continuous_const.add continuous_abs).pow 2))
      fun x => (by positivity : (0 : ℝ) < 2 * (1 + |x|) ^ 2).ne'⟩
  refine ⟨hmono, hbounds, hbot, htop, hd, fun x => by simp only [hderiv]; positivity, hC1,
    hnotexp, hΔ1, hΔ2, hΔ3, fun β hβ => ?_⟩
  obtain ⟨hratio, -, -, hstat⟩ := two_strategy hpos (N := 4) (by norm_num)
    (groupAdvantage 4 3 ![-1, -1, 11] ![0, 0, 0]) β hμ0 hμ1
  have hneg : ((1 + -β / (1 + |-β|)) / 2) / ((1 + β / (1 + |β|)) / 2) = 1 / (1 + 2 * β) := by
    rw [abs_neg, abs_of_pos hβ]
    field_simp
    ring
  have hthree : ((1 + β * 3 / (1 + |β * 3|)) / 2) / ((1 + -(β * 3) / (1 + |-(β * 3)|)) / 2) =
      1 + 6 * β := by
    rw [abs_neg, abs_of_pos (by positivity : 0 < β * 3)]
    have : (0 : ℝ) < 1 + β * 3 := by positivity
    field_simp
    ring
  have hval : fixation (fun x : ℝ => (1 + x / (1 + |x|)) / 2) β 4
      (groupAdvantage 4 3 ![-1, -1, 11] ![0, 0, 0]) /
      fixation (fun x : ℝ => (1 + x / (1 + |x|)) / 2) β 4
        (fun k => -groupAdvantage 4 3 ![-1, -1, 11] ![0, 0, 0] (4 - k)) =
        (1 + 6 * β) / (1 + 2 * β) ^ 2 := by
    rw [hratio, show Ico 1 4 = {1, 2, 3} by decide]
    simp only [prod_insert (show (1 : ℕ) ∉ ({2, 3} : Finset ℕ) by decide),
      prod_insert (show (2 : ℕ) ∉ ({3} : Finset ℕ) by decide), prod_singleton, hΔ1, hΔ2, hΔ3,
      mul_neg, mul_one, neg_neg]
    rw [hneg, hthree]
    field_simp
  have hq : 0 < (1 + 6 * β) / (1 + 2 * β) ^ 2 := by positivity
  refine ⟨hval, fun hβ2 => ?_, fun hβ2 => ?_, fun x hx0 hx1 hx => ?_⟩
  · rw [hval]
    apply Real.log_pos
    rw [one_lt_div (by positivity)]
    nlinarith
  · rw [hval]
    apply Real.log_neg hq
    rw [div_lt_one (by positivity)]
    nlinarith
  · obtain ⟨hx0', hx1', -⟩ := hstat x hx0 hx1 hx
    set ρ₁₂ := fixation (fun x : ℝ => (1 + x / (1 + |x|)) / 2) β 4
      (groupAdvantage 4 3 ![-1, -1, 11] ![0, 0, 0])
    set ρ₂₁ := fixation (fun x : ℝ => (1 + x / (1 + |x|)) / 2) β 4
      (fun k => -groupAdvantage 4 3 ![-1, -1, 11] ![0, 0, 0] (4 - k))
    have hp₁₂ : 0 < ρ₁₂ := fixation_pos hpos (by norm_num)
    have hp₂₁ : 0 < ρ₂₁ := fixation_pos hpos (by norm_num)
    rw [hx0', hx1']
    constructor
    · intro hβ2
      rw [div_lt_div_iff_of_pos_right (by positivity), ← one_lt_div hp₂₁, hval,
        one_lt_div (by positivity)]
      nlinarith
    · intro hβ2
      rw [div_lt_div_iff_of_pos_right (by positivity), ← div_lt_one hp₂₁, hval,
        div_lt_one (by positivity)]
      nlinarith

end Domains.Biology.Ecology.PairwiseComparisonRanking
