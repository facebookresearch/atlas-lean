/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.BinomialExpectation
public import MathlibExt.Probability.MarkovChain.AbsorptionComparison
public import MathlibExt.Probability.MarkovChain.AbsorptionDerivative
import MathlibExt.Analysis.SpecialFunctions.Exp.ExpNeg
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Binomial chains: Moran's bounds, monotonicity and smooth dependence on the parameters

A *binomial chain* on the states `{0, 1, …, N}` (`Fin (N + 1)`) has parameters
`ξ : Fin (N + 1) → ℝ` and transition weights `C(N, j) (ξ i)^j (1 - ξ i)^(N - j)`
(`MathlibExt.Probability.BinomialChain.matrix`). When `0 ≤ ξ i ≤ 1` it moves from state `i` to a
state drawn from the binomial law `Bin(N, ξ i)`
(`MathlibExt.Probability.BinomialChain.matrix_mem_rowStochastic`): the next generation of a
Wright–Fisher population of `N` individuals in which each offspring independently has the first
type with probability `ξ i`. When `ξ 0 = 0`, `ξ N = 1` and `0 < ξ i < 1` at the interior states
(`MathlibExt.Probability.BinomialChain.IsAbsorbing`), the states `0` and `N` absorb, every
interior state reaches `N` in one step, and the fixation weight `fixationProb N ξ i` is the
probability that the chain started at `i` is absorbed at `N`
(`MathlibExt.Probability.BinomialChain.tendsto_pow_apply_last`).

*Comparison with constant selection.* Let the chain be absorbing. If `i / (i + (N - i) γ) ≤ ξ i`
at the interior states, for some `0 < γ < 1` (the success probabilities of a Wright–Fisher chain
whose second type has constant relative fitness `γ`), the generating-function bound
`E[ρ^{X'} | X = i] = (1 - ξ i + ξ i ρ)^N ≤ ρ^i` holds with `ρ = e^{-2(1-γ)}`, so
`(1 - ρ^j) / (1 - ρ^N)` is subharmonic and lies below the fixation probability; symmetrically
`ξ i ≤ i / (i + (N - i) α)` at the interior states, `0 < α < 1`, gives the upper bound
`(1 - θ^i) / (1 - θ^N)` with `θ = e^{-2(1-α)/α}`. The one-step bounds come from the concavity of
`t ↦ t e^{-2t}` on `(-∞, 1]` and the convexity of `t ↦ t e^{-2t/α}` on `[α, ∞)`
(`Real.concaveOn_mul_exp_neg_mul`, `Real.convexOn_mul_exp_neg_mul`). No optional stopping is
used: the comparison of sub- and superharmonic functions with harmonic extensions
(`Matrix.le_sum_limUnder_pow_apply_mul_of_subharmonic`,
`Matrix.sum_limUnder_pow_apply_mul_le_of_superharmonic`) replaces it.

*Monotonicity.* The binomial laws increase stochastically with their success probability, so for
an absorbing chain a monotone `ξ` gives a fixation probability that increases with the initial
state, strictly when `ξ` is strictly increasing.

*Smooth dependence.* Along a family `t ↦ ξ t` that is differentiable at `t₀` and absorbing near
`t₀`, the fixation probabilities are differentiable at `t₀`; their derivatives `D` vanish at `0`
and `N` and solve `D i = ξ' i Φ'(ξ i) + ∑_j P(i, j) D j` at the interior states, where `Φ` is the
binomial expectation of the fixation probability at `t₀`, increasing when `ξ t₀` is monotone. So,
when `ξ t₀` is monotone, raising (lowering) the success probabilities at some interior state, and
nowhere lowering (raising) them, gives a positive (negative) derivative at every interior state.

## Main results

* `MathlibExt.Probability.BinomialChain.matrix`,
  `MathlibExt.Probability.BinomialChain.fixationProb`,
  `MathlibExt.Probability.BinomialChain.IsAbsorbing`: the transition weights, the fixation weight
  and the conditions under which `0` and `N` absorb.
* The rows: `MathlibExt.Probability.BinomialChain.matrix_apply`,
  `MathlibExt.Probability.BinomialChain.sum_matrix`,
  `MathlibExt.Probability.BinomialChain.sum_matrix_mul_pow` (the generating function),
  `MathlibExt.Probability.BinomialChain.matrix_mem_rowStochastic` (for `0 ≤ ξ ≤ 1` the chain is
  stochastic), `MathlibExt.Probability.BinomialChain.matrix_zero_zero`,
  `MathlibExt.Probability.BinomialChain.matrix_last_last`,
  `MathlibExt.Probability.BinomialChain.matrix_apply_last`,
  `MathlibExt.Probability.BinomialChain.matrix_pos` and
  `MathlibExt.Probability.BinomialChain.IsAbsorbing.mem_Icc`.
* The fixation weight of an absorbing chain:
  `MathlibExt.Probability.BinomialChain.tendsto_pow_apply_last` (it is the absorption
  probability at `N`), `MathlibExt.Probability.BinomialChain.fixationProb_zero`,
  `MathlibExt.Probability.BinomialChain.fixationProb_last`,
  `MathlibExt.Probability.BinomialChain.fixationProb_nonneg`,
  `MathlibExt.Probability.BinomialChain.fixationProb_le_one` and
  `MathlibExt.Probability.BinomialChain.fixationProb_eq_sum` (the first-step equations).
* `MathlibExt.Probability.BinomialChain.le_fixationProb_of_subharmonic`,
  `MathlibExt.Probability.BinomialChain.fixationProb_le_of_superharmonic`: comparison with sub- and
  superharmonic functions.
* `MathlibExt.Probability.BinomialChain.moran_lower_ineq`,
  `MathlibExt.Probability.BinomialChain.moran_upper_ineq`: Moran's inequalities in the frequency
  `u = i / N`; `MathlibExt.Probability.BinomialChain.sum_matrix_mul_pow_le`,
  `MathlibExt.Probability.BinomialChain.pow_le_sum_matrix_mul_pow`: the one-step bounds.
* `MathlibExt.Probability.BinomialChain.one_sub_pow_div_le_fixationProb`,
  `MathlibExt.Probability.BinomialChain.fixationProb_le_one_sub_pow_div`: Moran's bounds for the
  fixation probability.
* `MathlibExt.Probability.BinomialChain.monotone_pow_apply_last`,
  `MathlibExt.Probability.BinomialChain.monotone_fixationProb`,
  `MathlibExt.Probability.BinomialChain.strictMono_fixationProb`: monotonicity in the initial
  state.
* `MathlibExt.Probability.BinomialChain.exists_hasDerivAt_fixationProb`,
  `MathlibExt.Probability.BinomialChain.exists_hasDerivAt_fixationProb_pos`,
  `MathlibExt.Probability.BinomialChain.exists_hasDerivAt_fixationProb_neg`: differentiability
  along a family of success probabilities, and the sign of the derivative.

## References

* T. Chumley, O. Aydogmus, A. Matzavinos and A. Roitershtein, *Moran-type bounds for the fixation
  probability in a frequency-dependent Wright–Fisher model*, arXiv:1609.00838 (2016), Lemma 3.3,
  Theorem 3.4, Proposition 3.6 and Corollary 3.7, with their proofs in Section 5; published in
  J. Math. Biol. 76 (2018), 1–35.
* P. A. P. Moran, *The survival of a mutant gene under selection. II*, J. Austral. Math. Soc. 1
  (1960), 485–491, from which Chumley et al. take the inequalities and the constants `ρ`, `θ`.
-/

@[expose] public section

open Finset Filter Topology Real

namespace MathlibExt.Probability.BinomialChain

/-- **Transition weights of a binomial chain.** On the states `{0, …, N}` (`Fin (N + 1)`), with
parameters `ξ : Fin (N + 1) → ℝ`, the entry from `i` to `j` is
`C(N, j) (ξ i)^j (1 - ξ i)^(N - j)`, for every real `ξ`.

Source: T. Chumley, O. Aydogmus, A. Matzavinos and A. Roitershtein, arXiv:1609.00838 (2016),
Section 2 (the Wright–Fisher transition kernel) and Section 3.3 (the `(N, ξ)`-binomial
processes). -/
noncomputable def matrix (N : ℕ) (ξ : Fin (N + 1) → ℝ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  fun i j => (N.choose j : ℝ) * ξ i ^ (j : ℕ) * (1 - ξ i) ^ (N - j)

/-- **Fixation weight of a binomial chain.** For parameters `ξ : Fin (N + 1) → ℝ` and
`P = matrix N ξ`, the limit `limUnder atTop fun n => Pⁿ(i, N)` of the `n`-step transition weights
from `i` to `N`, for every real `ξ`; Lean's `limUnder` takes a junk value when the limit does not
exist.

Source: D. A. Levin, Y. Peres and E. L. Wilmer, *Markov Chains and Mixing Times*, 2nd ed. (2017),
Section 9.2 (absorption probabilities); T. Chumley, O. Aydogmus, A. Matzavinos and
A. Roitershtein, arXiv:1609.00838 (2016), Section 2 (the fixation probability `p_N(i)`). -/
noncomputable def fixationProb (N : ℕ) (ξ : Fin (N + 1) → ℝ) (i : Fin (N + 1)) : ℝ :=
  limUnder atTop fun n => (matrix N ξ ^ n) i (Fin.last N)

/-- **Absorbing binomial chain.** The conditions on the parameters `ξ : Fin (N + 1) → ℝ` of a
binomial chain on `{0, …, N}`: `ξ 0 = 0`, `ξ N = 1`, and `0 < ξ i < 1` at every interior state
`0 < i < N`.

Source: T. Chumley, O. Aydogmus, A. Matzavinos and A. Roitershtein, arXiv:1609.00838 (2016),
Section 5.3, condition (i) of the comparison proposition in the proof of Corollary 3.7
(`ξ_0 = 0`, `ξ_N = 1`, interior values in `(0, 1)`). -/
structure IsAbsorbing (N : ℕ) (ξ : Fin (N + 1) → ℝ) : Prop where
  zero : ξ 0 = 0
  last : ξ (Fin.last N) = 1
  interior : ∀ i : Fin (N + 1), 0 < (i : ℕ) → (i : ℕ) < N → 0 < ξ i ∧ ξ i < 1

variable {N : ℕ} {ξ : Fin (N + 1) → ℝ}

/-- **Entries of a binomial chain.** For every real `ξ`, the entry of `matrix N ξ` from `i` to
`j` is `C(N, j) (ξ i)^j (1 - ξ i)^(N - j)`.

Source: the definition (`MathlibExt.Probability.BinomialChain.matrix`). -/
theorem matrix_apply (i j : Fin (N + 1)) :
    matrix N ξ i j = (N.choose j : ℝ) * ξ i ^ (j : ℕ) * (1 - ξ i) ^ (N - j) := rfl

-- An absorbing binomial chain has at least two states.
private theorem IsAbsorbing.one_le (hξ : IsAbsorbing N ξ) : 1 ≤ N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have h0 := hξ.zero
    have h1 := hξ.last
    rw [show (Fin.last 0 : Fin 1) = 0 from rfl, h0] at h1
    exact absurd h1 zero_ne_one
  · exact hN

/-- **The parameters of an absorbing binomial chain lie in `[0, 1]`.** If `ξ` satisfies
`MathlibExt.Probability.BinomialChain.IsAbsorbing`, then `0 ≤ ξ i ≤ 1` at every state `i`.

Source: derived here from the three conditions. -/
theorem IsAbsorbing.mem_Icc (hξ : IsAbsorbing N ξ) (i : Fin (N + 1)) : ξ i ∈ Set.Icc 0 1 := by
  by_cases h0 : (i : ℕ) = 0
  · rw [show i = 0 from Fin.ext h0, hξ.zero]
    exact ⟨le_rfl, zero_le_one⟩
  by_cases hN : (i : ℕ) = N
  · rw [show i = Fin.last N from Fin.ext (by simp [hN]), hξ.last]
    exact ⟨zero_le_one, le_rfl⟩
  have := hξ.interior i (Nat.pos_of_ne_zero h0) (lt_of_le_of_ne (Nat.lt_succ_iff.mp i.2) hN)
  exact ⟨this.1.le, this.2.le⟩

-- The interior states are those other than `0` and `N`.
private theorem lt_of_not_mem_pair {i : Fin (N + 1)}
    (hi : i ∉ ({0, Fin.last N} : Finset (Fin (N + 1)))) : 0 < (i : ℕ) ∧ (i : ℕ) < N := by
  simp only [mem_insert, mem_singleton, not_or] at hi
  refine ⟨Nat.pos_of_ne_zero fun h => hi.1 (Fin.ext h), lt_of_le_of_ne (Nat.lt_succ_iff.mp i.2)
    fun h => hi.2 (Fin.ext (by simp [h]))⟩

/-- **Generating function of a row of a binomial chain.** For every real `ξ` and `x`,
`∑_j P(i, j) x^j = (1 - ξ i + ξ i x)^N` for `P = matrix N ξ`; for `0 ≤ ξ i ≤ 1` this is
`E[x^{X'}]` for `X' ∼ Bin(N, ξ i)`.

Source: the binomial theorem (`ProbabilityTheory.sum_binomial_mul_pow`). -/
theorem sum_matrix_mul_pow (i : Fin (N + 1)) (x : ℝ) :
    ∑ j, matrix N ξ i j * x ^ (j : ℕ) = (1 - ξ i + ξ i * x) ^ N := by
  rw [← ProbabilityTheory.sum_binomial_mul_pow, ← Fin.sum_univ_eq_sum_range
    (fun k => (N.choose k : ℝ) * ξ i ^ k * (1 - ξ i) ^ (N - k) * x ^ k)]
  rfl

-- A row of a binomial chain against a function of the states, as a sum over `0, …, N`.
private theorem sum_matrix_mul (i : Fin (N + 1)) (v : Fin (N + 1) → ℝ) :
    ∑ j, matrix N ξ i j * v j =
      ∑ k ∈ range (N + 1),
        (N.choose k : ℝ) * ξ i ^ k * (1 - ξ i) ^ (N - k) * v (Fin.ofNat (N + 1) k) := by
  rw [← Fin.sum_univ_eq_sum_range
    (fun k => (N.choose k : ℝ) * ξ i ^ k * (1 - ξ i) ^ (N - k) * v (Fin.ofNat (N + 1) k))]
  exact sum_congr rfl fun j _ => by rw [Fin.ofNat_val_eq_self]; rfl

/-- **The rows of a binomial chain sum to one.** For every real `ξ` and every state `i`,
`∑_j P(i, j) = 1` for `P = matrix N ξ`.

Source: the binomial theorem (`MathlibExt.Probability.BinomialChain.sum_matrix_mul_pow` at
`x = 1`). -/
theorem sum_matrix (i : Fin (N + 1)) : ∑ j, matrix N ξ i j = 1 := by
  have h := sum_matrix_mul_pow (ξ := ξ) i 1
  simp only [one_pow, mul_one, sub_add_cancel] at h
  exact h

/-- **A binomial chain is stochastic.** If `0 ≤ ξ i ≤ 1` for every state `i`, then `matrix N ξ`
is a stochastic matrix, whose row `i` is the binomial law `Bin(N, ξ i)` on `{0, …, N}`.

Source: the binomial theorem; derived here. -/
theorem matrix_mem_rowStochastic (hξ : ∀ i, ξ i ∈ Set.Icc 0 1) :
    matrix N ξ ∈ Matrix.rowStochastic ℝ (Fin (N + 1)) := by
  refine Matrix.mem_rowStochastic_iff_sum.mpr ⟨fun i j => ?_, fun i => sum_matrix i⟩
  have h0 := (hξ i).1
  have h1 := sub_nonneg.mpr (hξ i).2
  rw [matrix_apply]
  positivity

/-- **`0` absorbs when `ξ 0 = 0`.** If `ξ 0 = 0`, the entry of `matrix N ξ` from `0` to `0` is
`1`.

Source: derived here from `MathlibExt.Probability.BinomialChain.matrix_apply`. -/
theorem matrix_zero_zero (h0 : ξ 0 = 0) : matrix N ξ 0 0 = 1 := by
  simp [matrix_apply, h0]

/-- **`N` absorbs when `ξ N = 1`.** If `ξ N = 1`, the entry of `matrix N ξ` from `N` to `N` is
`1`.

Source: derived here from `MathlibExt.Probability.BinomialChain.matrix_apply`. -/
theorem matrix_last_last (h1 : ξ (Fin.last N) = 1) : matrix N ξ (Fin.last N) (Fin.last N) = 1 := by
  simp [matrix_apply, h1]

/-- **The one-step weight of reaching `N`.** For every real `ξ` and every state `i`, the entry of
`matrix N ξ` from `i` to `N` is `(ξ i)^N`.

Source: derived here from `MathlibExt.Probability.BinomialChain.matrix_apply`. -/
theorem matrix_apply_last (i : Fin (N + 1)) : matrix N ξ i (Fin.last N) = ξ i ^ N := by
  simp [matrix_apply]

/-- **An absorbing binomial chain moves from an interior state to every state.** If `ξ`
satisfies `MathlibExt.Probability.BinomialChain.IsAbsorbing` and `0 < i < N`, every entry of row
`i` of `matrix N ξ` is positive.

Source: derived here; `0 < ξ i < 1` at interior states. -/
theorem matrix_pos (hξ : IsAbsorbing N ξ) {i : Fin (N + 1)} (hi0 : 0 < (i : ℕ)) (hiN : (i : ℕ) < N)
    (j : Fin (N + 1)) : 0 < matrix N ξ i j := by
  obtain ⟨h0, h1⟩ := hξ.interior i hi0 hiN
  have hc : (0 : ℝ) < N.choose j := Nat.cast_pos.mpr (Nat.choose_pos (Nat.lt_succ_iff.mp j.2))
  have h1' : 0 < 1 - ξ i := sub_pos.mpr h1
  rw [matrix_apply]
  positivity

-- For an absorbing binomial chain, `{0, N}` is a set of absorbing states that every other state
-- reaches.
private theorem absorbing_pair (hξ : IsAbsorbing N ξ) :
    ∀ b ∈ ({0, Fin.last N} : Finset (Fin (N + 1))), matrix N ξ b b = 1 := by
  intro b hb
  simp only [mem_insert, mem_singleton] at hb
  rcases hb with rfl | rfl
  · exact matrix_zero_zero hξ.zero
  · exact matrix_last_last hξ.last

private theorem reaches_pair (hξ : IsAbsorbing N ξ) :
    ∀ x ∉ ({0, Fin.last N} : Finset (Fin (N + 1))),
      ∃ n, ∃ b ∈ ({0, Fin.last N} : Finset (Fin (N + 1))), 0 < (matrix N ξ ^ n) x b := by
  intro x hx
  obtain ⟨hx0, hxN⟩ := lt_of_not_mem_pair hx
  exact ⟨1, Fin.last N, by simp, by rw [pow_one]; exact matrix_pos hξ hx0 hxN _⟩

-- `0` and `N` are distinct states of an absorbing binomial chain.
private theorem IsAbsorbing.zero_ne_last (hξ : IsAbsorbing N ξ) :
    (0 : Fin (N + 1)) ≠ Fin.last N := by
  intro h
  have := congrArg Fin.val h
  simp only [Fin.val_zero, Fin.val_last] at this
  exact absurd hξ.one_le (by omega)

/-! ### Fixation probabilities -/

/-- **An absorbing binomial chain started at `N` fixes.** If `ξ` satisfies
`MathlibExt.Probability.BinomialChain.IsAbsorbing`, then `fixationProb N ξ N = 1`.

Source: derived here; `N` absorbs (`Matrix.limUnder_pow_apply_self_of_absorbing`). -/
theorem fixationProb_last (hξ : IsAbsorbing N ξ) : fixationProb N ξ (Fin.last N) = 1 :=
  Matrix.limUnder_pow_apply_self_of_absorbing (matrix_mem_rowStochastic hξ.mem_Icc)
    (matrix_last_last hξ.last)

/-- **An absorbing binomial chain started at `0` never reaches `N`.** If `ξ` satisfies
`MathlibExt.Probability.BinomialChain.IsAbsorbing`, then `fixationProb N ξ 0 = 0`.

Source: derived here; `0` absorbs (`Matrix.limUnder_pow_apply_eq_zero_of_absorbing`). -/
theorem fixationProb_zero (hξ : IsAbsorbing N ξ) : fixationProb N ξ 0 = 0 :=
  Matrix.limUnder_pow_apply_eq_zero_of_absorbing (matrix_mem_rowStochastic hξ.mem_Icc)
    (matrix_zero_zero hξ.zero) hξ.zero_ne_last

/-- **The fixation weight of an absorbing binomial chain is nonnegative.** If `ξ` satisfies
`MathlibExt.Probability.BinomialChain.IsAbsorbing`, then `0 ≤ fixationProb N ξ i` for every
state `i`.

Source: derived here (`Matrix.limUnder_pow_apply_nonneg`). -/
theorem fixationProb_nonneg (hξ : IsAbsorbing N ξ) (i : Fin (N + 1)) : 0 ≤ fixationProb N ξ i :=
  Matrix.limUnder_pow_apply_nonneg (matrix_mem_rowStochastic hξ.mem_Icc) (matrix_last_last hξ.last)
    i

/-- **The fixation weight of an absorbing binomial chain is at most one.** If `ξ` satisfies
`MathlibExt.Probability.BinomialChain.IsAbsorbing`, then `fixationProb N ξ i ≤ 1` for every
state `i`.

Source: derived here (`Matrix.limUnder_pow_apply_le_one`). -/
theorem fixationProb_le_one (hξ : IsAbsorbing N ξ) (i : Fin (N + 1)) : fixationProb N ξ i ≤ 1 :=
  Matrix.limUnder_pow_apply_le_one (matrix_mem_rowStochastic hξ.mem_Icc)
    (matrix_last_last hξ.last) i

/-- **The fixation weight of an absorbing binomial chain is its absorption probability.** If `ξ`
satisfies `MathlibExt.Probability.BinomialChain.IsAbsorbing`, then `P = matrix N ξ` is stochastic
and `N` absorbs, and the `n`-step transition weights `Pⁿ(i, N)` converge to
`fixationProb N ξ i`: it is the probability that the chain started at `i` is absorbed at `N`.

Source: D. A. Levin, Y. Peres and E. L. Wilmer, *Markov Chains and Mixing Times*, 2nd ed. (2017),
Section 9.2; derived here from `Matrix.tendsto_pow_apply_of_absorbing`. -/
theorem tendsto_pow_apply_last (hξ : IsAbsorbing N ξ) (i : Fin (N + 1)) :
    Tendsto (fun n => (matrix N ξ ^ n) i (Fin.last N)) atTop (𝓝 (fixationProb N ξ i)) :=
  Matrix.tendsto_pow_apply_of_absorbing (matrix_mem_rowStochastic hξ.mem_Icc)
    (matrix_last_last hξ.last) i

/-- **First-step equations of the fixation weight.** If `ξ` satisfies
`MathlibExt.Probability.BinomialChain.IsAbsorbing`, then at every state `i`,
`fixationProb N ξ i = ∑_j P(i, j) fixationProb N ξ j` for `P = matrix N ξ`.

Source: D. A. Levin, Y. Peres and E. L. Wilmer, *Markov Chains and Mixing Times*, 2nd ed. (2017),
Section 9.2; derived here from `Matrix.limUnder_pow_apply_eq_sum_of_absorbing`. -/
theorem fixationProb_eq_sum (hξ : IsAbsorbing N ξ) (i : Fin (N + 1)) :
    fixationProb N ξ i = ∑ j, matrix N ξ i j * fixationProb N ξ j :=
  Matrix.limUnder_pow_apply_eq_sum_of_absorbing (matrix_mem_rowStochastic hξ.mem_Icc)
    (matrix_last_last hξ.last) i

/-- **Subharmonic functions lie below the fixation probability.** Let `ξ` make the binomial chain
on `{0, …, N}` absorbing (`MathlibExt.Probability.BinomialChain.IsAbsorbing`), and let
`v : Fin (N + 1) → ℝ` satisfy `v i ≤ ∑_j P(i, j) v j` at every interior state `0 < i < N`, where
`P = matrix N ξ`, with `v 0 ≤ 0` and `v N ≤ 1`. Then `v i ≤ fixationProb N ξ i` for every state
`i`.

Source: derived here from the comparison of subharmonic functions with harmonic extensions
(`Matrix.le_sum_limUnder_pow_apply_mul_of_subharmonic`). -/
theorem le_fixationProb_of_subharmonic (hξ : IsAbsorbing N ξ) {v : Fin (N + 1) → ℝ}
    (hv : ∀ i : Fin (N + 1), 0 < (i : ℕ) → (i : ℕ) < N → v i ≤ ∑ j, matrix N ξ i j * v j)
    (hv0 : v 0 ≤ 0) (hvN : v (Fin.last N) ≤ 1) (i : Fin (N + 1)) : v i ≤ fixationProb N ξ i := by
  have key := Matrix.le_sum_limUnder_pow_apply_mul_of_subharmonic
    (matrix_mem_rowStochastic hξ.mem_Icc) (absorbing_pair hξ) (reaches_pair hξ) (u := v)
    (fun x hx => hv x (lt_of_not_mem_pair hx).1 (lt_of_not_mem_pair hx).2) i
  rw [sum_pair hξ.zero_ne_last] at key
  have h0 : 0 ≤ limUnder atTop fun n => (matrix N ξ ^ n) i 0 :=
    Matrix.limUnder_pow_apply_nonneg (matrix_mem_rowStochastic hξ.mem_Icc)
      (matrix_zero_zero hξ.zero) i
  have h1 := fixationProb_nonneg hξ i
  change v i ≤ (limUnder atTop fun n => (matrix N ξ ^ n) i 0) * v 0 +
    fixationProb N ξ i * v (Fin.last N) at key
  nlinarith

/-- **Superharmonic functions lie above the fixation probability.** Let `ξ` make the binomial
chain on `{0, …, N}` absorbing (`MathlibExt.Probability.BinomialChain.IsAbsorbing`), and let
`v : Fin (N + 1) → ℝ` satisfy `∑_j P(i, j) v j ≤ v i` at every interior state `0 < i < N`, where
`P = matrix N ξ`, with `0 ≤ v 0` and `1 ≤ v N`. Then `fixationProb N ξ i ≤ v i` for every state
`i`.

Source: derived here from the comparison of superharmonic functions with harmonic extensions
(`Matrix.sum_limUnder_pow_apply_mul_le_of_superharmonic`). -/
theorem fixationProb_le_of_superharmonic (hξ : IsAbsorbing N ξ) {v : Fin (N + 1) → ℝ}
    (hv : ∀ i : Fin (N + 1), 0 < (i : ℕ) → (i : ℕ) < N → ∑ j, matrix N ξ i j * v j ≤ v i)
    (hv0 : 0 ≤ v 0) (hvN : 1 ≤ v (Fin.last N)) (i : Fin (N + 1)) : fixationProb N ξ i ≤ v i := by
  have key := Matrix.sum_limUnder_pow_apply_mul_le_of_superharmonic
    (matrix_mem_rowStochastic hξ.mem_Icc) (absorbing_pair hξ) (reaches_pair hξ) (u := v)
    (fun x hx => hv x (lt_of_not_mem_pair hx).1 (lt_of_not_mem_pair hx).2) i
  rw [sum_pair hξ.zero_ne_last] at key
  have h0 : 0 ≤ limUnder atTop fun n => (matrix N ξ ^ n) i 0 :=
    Matrix.limUnder_pow_apply_nonneg (matrix_mem_rowStochastic hξ.mem_Icc)
      (matrix_zero_zero hξ.zero) i
  have h1 := fixationProb_nonneg hξ i
  change (limUnder atTop fun n => (matrix N ξ ^ n) i 0) * v 0 +
    fixationProb N ξ i * v (Fin.last N) ≤ v i at key
  nlinarith

/-! ### Moran's bounds -/

/-- **Moran's lower inequality.** For `γ ≤ 1` and `0 ≤ u ≤ 1`,
`γ + (e^{-2(1-γ)} - γ) u ≤ (γ + (1 - γ) u) e^{-2(1-γ) u}`. When moreover `γ > 0`, the factor
`γ + (1 - γ) u = u + γ (1 - u)` is positive, and dividing by it gives
`1 - (1 - ρ) u / (u + γ (1 - u)) ≤ ρ^u` for `ρ = e^{-2(1-γ)}`.

Source: T. Chumley, O. Aydogmus, A. Matzavinos and A. Roitershtein, arXiv:1609.00838 (2016),
proof of Lemma 3.3 (Section 5.1), which takes the inequality and the constant `ρ` from
P. A. P. Moran, J. Austral. Math. Soc. 1 (1960), 485–491. Derived here from the concavity of
`t ↦ t e^{-2t}` on `(-∞, 1]` (`Real.concaveOn_mul_exp_neg_mul`) between `γ` and `1`. -/
theorem moran_lower_ineq {γ u : ℝ} (hγ1 : γ ≤ 1) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    γ + (exp (-2 * (1 - γ)) - γ) * u ≤ (γ + (1 - γ) * u) * exp (-2 * (1 - γ) * u) := by
  have hconc := Real.concaveOn_mul_exp_neg_mul (k := 2) two_pos
  have h2 : (2 : ℝ) / 2 = 1 := by norm_num
  have hγm : γ ∈ Set.Iic ((2 : ℝ) / 2) := by rw [h2]; exact hγ1
  have h1m : (1 : ℝ) ∈ Set.Iic ((2 : ℝ) / 2) := by rw [h2]; exact Set.mem_Iic.mpr le_rfl
  have key := hconc.2 hγm h1m (sub_nonneg.mpr hu1) hu0 (by ring)
  simp only [smul_eq_mul] at key
  have e1 : exp (2 * γ) * exp (-(2 * γ)) = 1 := by rw [← exp_add]; simp
  have e2 : exp (2 * γ) * exp (-(2 * 1)) = exp (-2 * (1 - γ)) := by
    rw [← exp_add]; congr 1; ring
  have e3 : exp (2 * γ) * exp (-(2 * ((1 - u) * γ + u * 1))) = exp (-2 * (1 - γ) * u) := by
    rw [← exp_add]; congr 1; ring
  have hE := (exp_pos (2 * γ)).le
  have h := mul_le_mul_of_nonneg_left key hE
  have hl : exp (2 * γ) * ((1 - u) * (γ * exp (-(2 * γ))) + u * (1 * exp (-(2 * 1)))) =
      γ + (exp (-2 * (1 - γ)) - γ) * u := by
    have : exp (2 * γ) * ((1 - u) * (γ * exp (-(2 * γ))) + u * (1 * exp (-(2 * 1)))) =
        (1 - u) * γ * (exp (2 * γ) * exp (-(2 * γ))) + u * (exp (2 * γ) * exp (-(2 * 1))) := by
      ring
    rw [this, e1, e2]
    ring
  have hr : exp (2 * γ) * (((1 - u) * γ + u * 1) * exp (-(2 * ((1 - u) * γ + u * 1)))) =
      (γ + (1 - γ) * u) * exp (-2 * (1 - γ) * u) := by
    rw [mul_left_comm, e3]
    ring
  linarith

/-- **Moran's upper inequality.** For `0 < α ≤ 1` and `0 ≤ u ≤ 1`,
`(α + (1 - α) u) e^{-2(1-α) u / α} ≤ α + (e^{-2(1-α)/α} - α) u`. Dividing by the positive factor
`α + (1 - α) u = u + α (1 - u)`, it says `θ^u ≤ 1 - (1 - θ) u / (u + α (1 - u))` for
`θ = e^{-2(1-α)/α}`.

Source: T. Chumley, O. Aydogmus, A. Matzavinos and A. Roitershtein, arXiv:1609.00838 (2016),
proof of Lemma 3.3 (Section 5.1), which takes the inequality and the constant `θ` from
P. A. P. Moran, J. Austral. Math. Soc. 1 (1960), 485–491. Derived here from the convexity of
`t ↦ t e^{-2t/α}` on `[α, ∞)` (`Real.convexOn_mul_exp_neg_mul`) between `α` and `1`. -/
theorem moran_upper_ineq {α u : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    (α + (1 - α) * u) * exp (-2 * (1 - α) / α * u) ≤ α + (exp (-2 * (1 - α) / α) - α) * u := by
  have hk : 0 < 2 / α := by positivity
  have hconv := Real.convexOn_mul_exp_neg_mul hk
  have h2 : 2 / (2 / α) = α := by field_simp
  have hαm : α ∈ Set.Ici (2 / (2 / α)) := by rw [h2]; exact Set.mem_Ici.mpr le_rfl
  have h1m : (1 : ℝ) ∈ Set.Ici (2 / (2 / α)) := by rw [h2]; exact hα1
  have key := hconv.2 hαm h1m (sub_nonneg.mpr hu1) hu0 (by ring)
  simp only [smul_eq_mul] at key
  have e1 : exp 2 * exp (-(2 / α * α)) = 1 := by
    rw [← exp_add, show 2 + -(2 / α * α) = 0 by field_simp; ring, exp_zero]
  have e2 : exp 2 * exp (-(2 / α * 1)) = exp (-2 * (1 - α) / α) := by
    rw [← exp_add]; congr 1; field_simp; ring
  have e3 : exp 2 * exp (-(2 / α * ((1 - u) * α + u * 1))) = exp (-2 * (1 - α) / α * u) := by
    rw [← exp_add]; congr 1; field_simp; ring
  have hE := (exp_pos 2).le
  have h := mul_le_mul_of_nonneg_left key hE
  have hl : exp 2 * (((1 - u) * α + u * 1) * exp (-(2 / α * ((1 - u) * α + u * 1)))) =
      (α + (1 - α) * u) * exp (-2 * (1 - α) / α * u) := by
    rw [mul_left_comm, e3]
    ring
  have hr : exp 2 * ((1 - u) * (α * exp (-(2 / α * α))) + u * (1 * exp (-(2 / α * 1)))) =
      α + (exp (-2 * (1 - α) / α) - α) * u := by
    have : exp 2 * ((1 - u) * (α * exp (-(2 / α * α))) + u * (1 * exp (-(2 / α * 1)))) =
        (1 - u) * α * (exp 2 * exp (-(2 / α * α))) + u * (exp 2 * exp (-(2 / α * 1))) := by
      ring
    rw [this, e1, e2]
    ring
  linarith

-- For `0 < i < N`, the selection envelope `i / (i + (N - i) γ)` in terms of the frequency
-- `u = i / N`.
private theorem envelope_eq {i N : ℕ} (hi0 : 0 < i) (hiN : i < N) (γ : ℝ) :
    (i : ℝ) / (i + (N - i) * γ) = ((i : ℝ) / N) / (γ + (1 - γ) * ((i : ℝ) / N)) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have h : γ + (1 - γ) * ((i : ℝ) / N) = (i + (N - i) * γ) / N := by
    field_simp
    ring
  rw [h, div_div_div_cancel_right₀ hN.ne']

/-- **Moran's one-step bound from below.** For `0 < γ < 1`, `ρ = e^{-2(1-γ)}` and an interior
state `0 < i < N` with `i / (i + (N - i) γ) ≤ ξ i ≤ 1`, the binomial chain satisfies
`∑_j P(i, j) ρ^j ≤ ρ^i`, that is `E[ρ^{X'} | X = i] ≤ ρ^i`.

Source: T. Chumley, O. Aydogmus, A. Matzavinos and A. Roitershtein, arXiv:1609.00838 (2016),
Lemma 3.3(a), (c); derived here from the generating function
(`MathlibExt.Probability.BinomialChain.sum_matrix_mul_pow`) and Moran's lower inequality
(`MathlibExt.Probability.BinomialChain.moran_lower_ineq`) at `u = i / N`. -/
theorem sum_matrix_mul_pow_le {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) {i : Fin (N + 1)}
    (hi0 : 0 < (i : ℕ)) (hiN : (i : ℕ) < N) (hξ1 : ξ i ≤ 1)
    (hlow : (i : ℝ) / (i + (N - i) * γ) ≤ ξ i) :
    ∑ j, matrix N ξ i j * exp (-2 * (1 - γ)) ^ (j : ℕ) ≤ exp (-2 * (1 - γ)) ^ (i : ℕ) := by
  set ρ := exp (-2 * (1 - γ)) with hρ
  have hN : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  set u : ℝ := (i : ℝ) / N with hu
  have hu0 : 0 ≤ u := by rw [hu]; positivity
  have hu1 : u ≤ 1 := by
    rw [hu, div_le_one hN]
    exact_mod_cast hiN.le
  have hs : 0 < γ + (1 - γ) * u := by nlinarith
  have hρ1 : ρ < 1 := by rw [hρ]; exact exp_lt_one_iff.mpr (by nlinarith)
  have hρ0 : 0 < ρ := exp_pos _
  have hiNr : ((i : ℕ) : ℝ) < N := by exact_mod_cast hiN
  have hξ0 : 0 ≤ ξ i := le_trans (div_nonneg (Nat.cast_nonneg _) (by nlinarith)) hlow
  rw [sum_matrix_mul_pow]
  have hbase : 1 - ξ i + ξ i * ρ ≤ exp (-2 * (1 - γ) * u) := by
    have h2 : 1 - ξ i + ξ i * ρ ≤ 1 - (1 - ρ) * (u / (γ + (1 - γ) * u)) := by
      rw [hu, ← envelope_eq hi0 hiN γ]
      nlinarith [mul_le_mul_of_nonneg_left hlow (sub_nonneg.mpr hρ1.le)]
    have h3 : 1 - (1 - ρ) * (u / (γ + (1 - γ) * u)) =
        (γ + (ρ - γ) * u) / (γ + (1 - γ) * u) := by
      field_simp
      ring
    have h4 : (γ + (ρ - γ) * u) / (γ + (1 - γ) * u) ≤ exp (-2 * (1 - γ) * u) := by
      rw [div_le_iff₀ hs]
      have := moran_lower_ineq hγ1.le hu0 hu1
      rw [← hρ] at this
      linarith
    linarith
  have hbase0 : 0 ≤ 1 - ξ i + ξ i * ρ := by nlinarith
  calc (1 - ξ i + ξ i * ρ) ^ N ≤ exp (-2 * (1 - γ) * u) ^ N := pow_le_pow_left₀ hbase0 hbase N
    _ = ρ ^ (i : ℕ) := by
      rw [hρ, ← exp_nat_mul, ← exp_nat_mul]
      congr 1
      rw [hu]
      field_simp

/-- **Moran's one-step bound from above.** For `0 < α < 1`, `θ = e^{-2(1-α)/α}` and an interior
state `0 < i < N` with `ξ i ≤ i / (i + (N - i) α)`, the binomial chain satisfies
`θ^i ≤ ∑_j P(i, j) θ^j`, that is `θ^i ≤ E[θ^{X'} | X = i]`.

Source: T. Chumley, O. Aydogmus, A. Matzavinos and A. Roitershtein, arXiv:1609.00838 (2016),
Lemma 3.3(b), (c); derived here from the generating function
(`MathlibExt.Probability.BinomialChain.sum_matrix_mul_pow`) and Moran's upper inequality
(`MathlibExt.Probability.BinomialChain.moran_upper_ineq`) at `u = i / N`. -/
theorem pow_le_sum_matrix_mul_pow {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {i : Fin (N + 1)}
    (hi0 : 0 < (i : ℕ)) (hiN : (i : ℕ) < N)
    (hhigh : ξ i ≤ (i : ℝ) / (i + (N - i) * α)) :
    exp (-2 * (1 - α) / α) ^ (i : ℕ) ≤ ∑ j, matrix N ξ i j * exp (-2 * (1 - α) / α) ^ (j : ℕ) := by
  set θ := exp (-2 * (1 - α) / α) with hθ
  have hN : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  set u : ℝ := (i : ℝ) / N with hu
  have hu0 : 0 ≤ u := by rw [hu]; positivity
  have hu1 : u ≤ 1 := by
    rw [hu, div_le_one hN]
    exact_mod_cast hiN.le
  have hs : 0 < α + (1 - α) * u := by nlinarith
  have hθ1 : θ < 1 := by
    rw [hθ]
    refine exp_lt_one_iff.mpr ?_
    have : 0 < 2 * (1 - α) / α := by
      have : 0 < 1 - α := by linarith
      positivity
    linarith [neg_div α (2 * (1 - α)), show -2 * (1 - α) / α = -(2 * (1 - α) / α) by ring]
  rw [sum_matrix_mul_pow]
  have hbase : exp (-2 * (1 - α) / α * u) ≤ 1 - ξ i + ξ i * θ := by
    have h2 : 1 - (1 - θ) * (u / (α + (1 - α) * u)) ≤ 1 - ξ i + ξ i * θ := by
      rw [hu, ← envelope_eq hi0 hiN α]
      nlinarith [mul_le_mul_of_nonneg_left hhigh (sub_nonneg.mpr hθ1.le)]
    have h3 : 1 - (1 - θ) * (u / (α + (1 - α) * u)) =
        (α + (θ - α) * u) / (α + (1 - α) * u) := by
      field_simp
      ring
    have h4 : exp (-2 * (1 - α) / α * u) ≤ (α + (θ - α) * u) / (α + (1 - α) * u) := by
      rw [le_div_iff₀ hs]
      have := moran_upper_ineq hα0 hα1.le hu0 hu1
      rw [← hθ] at this
      linarith
    linarith
  calc θ ^ (i : ℕ) = exp (-2 * (1 - α) / α * u) ^ N := by
        rw [hθ, ← exp_nat_mul, ← exp_nat_mul]
        congr 1
        rw [hu]
        field_simp
    _ ≤ (1 - ξ i + ξ i * θ) ^ N := pow_le_pow_left₀ (exp_pos _).le hbase N

/-- **Moran's lower bound for the fixation probability.** Let `ξ` make the binomial chain on
`{0, …, N}` absorbing (`MathlibExt.Probability.BinomialChain.IsAbsorbing`), let `0 < γ < 1`, and
suppose `i / (i + (N - i) γ) ≤ ξ i` at every interior state `0 < i < N`: the chain selects for the
first type at least as strongly as the Wright–Fisher chain with constant fitness ratio `γ`. Then
with `ρ = e^{-2(1-γ)}`, `(1 - ρ^i) / (1 - ρ^N) ≤ fixationProb N ξ i` for every state `i`.

Source: T. Chumley, O. Aydogmus, A. Matzavinos and A. Roitershtein, arXiv:1609.00838 (2016),
Theorem 3.4 (lower bound), proved there by optional stopping; derived here without optional
stopping, by comparing the subharmonic function
`(1 - ρ^j) / (1 - ρ^N)` with the fixation probability
(`MathlibExt.Probability.BinomialChain.le_fixationProb_of_subharmonic`). -/
theorem one_sub_pow_div_le_fixationProb (hξ : IsAbsorbing N ξ) {γ : ℝ} (hγ0 : 0 < γ)
    (hγ1 : γ < 1)
    (hlow : ∀ i : Fin (N + 1), 0 < (i : ℕ) → (i : ℕ) < N → (i : ℝ) / (i + (N - i) * γ) ≤ ξ i)
    (i : Fin (N + 1)) :
    (1 - exp (-2 * (1 - γ)) ^ (i : ℕ)) / (1 - exp (-2 * (1 - γ)) ^ N) ≤ fixationProb N ξ i := by
  set ρ := exp (-2 * (1 - γ)) with hρ
  have hρ1 : ρ < 1 := by rw [hρ]; exact exp_lt_one_iff.mpr (by nlinarith)
  have hρ0 : 0 < ρ := exp_pos _
  have hden : 0 < 1 - ρ ^ N := sub_pos.mpr (pow_lt_one₀ hρ0.le hρ1 (by have := hξ.one_le; omega))
  refine le_fixationProb_of_subharmonic hξ (v := fun j => (1 - ρ ^ (j : ℕ)) / (1 - ρ ^ N))
    (fun j hj0 hjN => ?_) (by simp) (by simp [div_self hden.ne']) i
  have hstep := sum_matrix_mul_pow_le hγ0 hγ1 hj0 hjN (hξ.mem_Icc j).2 (hlow j hj0 hjN)
  rw [← hρ] at hstep
  have hsum : ∑ k, matrix N ξ j k * ((1 - ρ ^ (k : ℕ)) / (1 - ρ ^ N)) =
      (1 - ∑ k, matrix N ξ j k * ρ ^ (k : ℕ)) / (1 - ρ ^ N) := by
    have h : ∑ k, matrix N ξ j k * ((1 - ρ ^ (k : ℕ)) / (1 - ρ ^ N)) =
        (∑ k, matrix N ξ j k - ∑ k, matrix N ξ j k * ρ ^ (k : ℕ)) / (1 - ρ ^ N) := by
      rw [← sum_sub_distrib, sum_div]
      exact sum_congr rfl fun k _ => by ring
    rw [h, sum_matrix j]
  rw [hsum]
  exact div_le_div_of_nonneg_right (by linarith) hden.le

/-- **Moran's upper bound for the fixation probability.** Let `ξ` make the binomial chain on
`{0, …, N}` absorbing (`MathlibExt.Probability.BinomialChain.IsAbsorbing`), let `0 < α < 1`, and
suppose `ξ i ≤ i / (i + (N - i) α)` at every interior state `0 < i < N`: the chain selects for the
first type at most as strongly as the Wright–Fisher chain with constant fitness ratio `α`. Then
with `θ = e^{-2(1-α)/α}`, `fixationProb N ξ i ≤ (1 - θ^i) / (1 - θ^N)` for every state `i`.

Source: T. Chumley, O. Aydogmus, A. Matzavinos and A. Roitershtein, arXiv:1609.00838 (2016),
Theorem 3.4 (upper bound), proved there by optional stopping; derived here without optional
stopping, by comparing the superharmonic
function `(1 - θ^j) / (1 - θ^N)` with the fixation probability
(`MathlibExt.Probability.BinomialChain.fixationProb_le_of_superharmonic`). -/
theorem fixationProb_le_one_sub_pow_div (hξ : IsAbsorbing N ξ) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1)
    (hhigh : ∀ i : Fin (N + 1), 0 < (i : ℕ) → (i : ℕ) < N → ξ i ≤ (i : ℝ) / (i + (N - i) * α))
    (i : Fin (N + 1)) :
    fixationProb N ξ i ≤
      (1 - exp (-2 * (1 - α) / α) ^ (i : ℕ)) / (1 - exp (-2 * (1 - α) / α) ^ N) := by
  set θ := exp (-2 * (1 - α) / α) with hθ
  have hθ1 : θ < 1 := by
    rw [hθ]
    refine exp_lt_one_iff.mpr ?_
    have : 0 < 2 * (1 - α) / α := by
      have : 0 < 1 - α := by linarith
      positivity
    linarith [show -2 * (1 - α) / α = -(2 * (1 - α) / α) by ring]
  have hθ0 : 0 < θ := exp_pos _
  have hden : 0 < 1 - θ ^ N := sub_pos.mpr (pow_lt_one₀ hθ0.le hθ1 (by have := hξ.one_le; omega))
  refine fixationProb_le_of_superharmonic hξ (v := fun j => (1 - θ ^ (j : ℕ)) / (1 - θ ^ N))
    (fun j hj0 hjN => ?_) (by simp) (by simp [div_self hden.ne']) i
  have hstep := pow_le_sum_matrix_mul_pow hα0 hα1 hj0 hjN (hhigh j hj0 hjN)
  rw [← hθ] at hstep
  have hsum : ∑ k, matrix N ξ j k * ((1 - θ ^ (k : ℕ)) / (1 - θ ^ N)) =
      (1 - ∑ k, matrix N ξ j k * θ ^ (k : ℕ)) / (1 - θ ^ N) := by
    have h : ∑ k, matrix N ξ j k * ((1 - θ ^ (k : ℕ)) / (1 - θ ^ N)) =
        (∑ k, matrix N ξ j k - ∑ k, matrix N ξ j k * θ ^ (k : ℕ)) / (1 - θ ^ N) := by
      rw [← sum_sub_distrib, sum_div]
      exact sum_congr rfl fun k _ => by ring
    rw [h, sum_matrix j]
  rw [hsum]
  exact div_le_div_of_nonneg_right (by linarith) hden.le

/-! ### Monotonicity in the initial state -/

-- The cast `Fin.ofNat (N + 1)` is monotone on `0, …, N`.
private theorem ofNat_le_ofNat_succ {k : ℕ} (hk : k < N) :
    Fin.ofNat (N + 1) k ≤ Fin.ofNat (N + 1) (k + 1) := by
  rw [Fin.le_iff_val_le_val, Fin.val_ofNat, Fin.val_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]
  omega

private theorem ofNat_self : Fin.ofNat (N + 1) N = Fin.last N := by
  ext
  simp

-- A row of a binomial chain against `v` is the binomial expectation of `v` at `ξ i`.
private theorem sum_matrix_mul_eq (i : Fin (N + 1)) (v : Fin (N + 1) → ℝ) :
    ∑ j, matrix N ξ i j * v j =
      (fun q => ∑ k ∈ range (N + 1),
        (N.choose k : ℝ) * q ^ k * (1 - q) ^ (N - k) * v (Fin.ofNat (N + 1) k)) (ξ i) :=
  sum_matrix_mul i v

/-- **The `n`-step probabilities of reaching `N` increase with the initial state.** If `ξ` makes
the binomial chain on `{0, …, N}` absorbing (`MathlibExt.Probability.BinomialChain.IsAbsorbing`)
and is monotone, then for every `n ∈ ℕ`, `i ↦ Pⁿ(i, N)` is monotone, where `P = matrix N ξ`.

Source: derived here, by induction on `n`, from the stochastic monotonicity of the binomial laws
(`ProbabilityTheory.monotoneOn_sum_binomial_mul`), which T. Chumley, O. Aydogmus, A. Matzavinos
and A. Roitershtein, arXiv:1609.00838 (2016), Proposition 3.6(ii), prove for their chain. -/
theorem monotone_pow_apply_last (hξ : IsAbsorbing N ξ) (hmono : Monotone ξ) (n : ℕ) :
    Monotone fun i => (matrix N ξ ^ n) i (Fin.last N) := by
  induction n with
  | zero =>
    intro i i' hii'
    simp only [pow_zero, Matrix.one_apply]
    by_cases hi : i = Fin.last N
    · have : i' = Fin.last N := le_antisymm (Fin.le_last _) (hi ▸ hii')
      simp [hi, this]
    · simp only [hi, ite_false]
      split_ifs <;> norm_num
  | succ n ih =>
    intro i i' hii'
    simp only [pow_succ', Matrix.mul_apply]
    rw [sum_matrix_mul_eq i, sum_matrix_mul_eq i']
    refine ProbabilityTheory.monotoneOn_sum_binomial_mul (fun k hk => ?_) (hξ.mem_Icc i)
      (hξ.mem_Icc i') (hmono hii')
    exact ih (ofNat_le_ofNat_succ hk)

/-- **The fixation probability increases with the initial state.** If `ξ` makes the binomial
chain on `{0, …, N}` absorbing (`MathlibExt.Probability.BinomialChain.IsAbsorbing`) and is
monotone, then `fixationProb N ξ` is monotone.

Source: derived here, as the limit of the monotone functions
`MathlibExt.Probability.BinomialChain.monotone_pow_apply_last`. -/
theorem monotone_fixationProb (hξ : IsAbsorbing N ξ) (hmono : Monotone ξ) :
    Monotone (fixationProb N ξ) := fun i i' hii' =>
  le_of_tendsto_of_tendsto' (tendsto_pow_apply_last hξ i) (tendsto_pow_apply_last hξ i')
    fun n => monotone_pow_apply_last hξ hmono n hii'

-- For an absorbing binomial chain, the fixation probability read on `0, …, N` rises from `0` to
-- `1`, and it is nondecreasing when `ξ` is monotone.
private theorem fixationProb_ofNat_mono (hξ : IsAbsorbing N ξ) (hmono : Monotone ξ) :
    ∀ k < N, fixationProb N ξ (Fin.ofNat (N + 1) k) ≤
      fixationProb N ξ (Fin.ofNat (N + 1) (k + 1)) :=
  fun _ hk => monotone_fixationProb hξ hmono (ofNat_le_ofNat_succ hk)

private theorem fixationProb_ofNat_lt (hξ : IsAbsorbing N ξ) :
    fixationProb N ξ (Fin.ofNat (N + 1) 0) < fixationProb N ξ (Fin.ofNat (N + 1) N) := by
  rw [ofNat_self, fixationProb_last hξ, show Fin.ofNat (N + 1) 0 = 0 from rfl, fixationProb_zero hξ]
  exact zero_lt_one

/-- **The fixation probability increases strictly with the initial state.** If `ξ` makes the
binomial chain on `{0, …, N}` absorbing (`MathlibExt.Probability.BinomialChain.IsAbsorbing`) and
is strictly increasing, then `fixationProb N ξ` is strictly increasing on `{0, …, N}`.

Source: T. Chumley, O. Aydogmus, A. Matzavinos and A. Roitershtein, arXiv:1609.00838 (2016),
Corollary 3.7(ii); derived here from the first-step equations `p i = E[p(X') | X = i]` at every
state and the strict increase of binomial expectations of a nondecreasing nonconstant function
(`ProbabilityTheory.strictMonoOn_sum_binomial_mul`). -/
theorem strictMono_fixationProb (hξ : IsAbsorbing N ξ) (hmono : StrictMono ξ) :
    StrictMono (fixationProb N ξ) := by
  intro i i' hii'
  rw [fixationProb_eq_sum hξ i, fixationProb_eq_sum hξ i', sum_matrix_mul_eq i,
    sum_matrix_mul_eq i']
  exact ProbabilityTheory.strictMonoOn_sum_binomial_mul (fixationProb_ofNat_mono hξ hmono.monotone)
    (fixationProb_ofNat_lt hξ) (hξ.mem_Icc i) (hξ.mem_Icc i') (hmono hii')

/-! ### Smooth dependence on the success probabilities -/

-- The core computation: along a family of success probabilities, differentiable at `t₀` and
-- absorbing near `t₀`, the derivatives of the fixation probabilities vanish at `0` and `N`, and
-- they solve `D i = ξ' i Φ'(ξ i) + ∑_j P(i, j) D j` at the interior states, where `Φ` is the
-- binomial expectation of the fixation probability at `t₀`.
private theorem exists_hasDerivAt_fixationProb_eq {ξ : ℝ → Fin (N + 1) → ℝ} {t₀ : ℝ}
    {ξ' : Fin (N + 1) → ℝ} (hev : ∀ᶠ t in 𝓝 t₀, IsAbsorbing N (ξ t))
    (hξ' : ∀ i, HasDerivAt (fun t => ξ t i) (ξ' i) t₀) :
    ∃ D : Fin (N + 1) → ℝ, (∀ i, HasDerivAt (fun t => fixationProb N (ξ t) i) (D i) t₀) ∧
      D 0 = 0 ∧ D (Fin.last N) = 0 ∧
      ∀ i : Fin (N + 1), 0 < (i : ℕ) → (i : ℕ) < N →
        D i = (∑ k ∈ range N, (fixationProb N (ξ t₀) (Fin.ofNat (N + 1) (k + 1)) -
            fixationProb N (ξ t₀) (Fin.ofNat (N + 1) k)) *
            (N * ((N - 1).choose k : ℝ) * ξ t₀ i ^ k * (1 - ξ t₀ i) ^ (N - 1 - k))) * ξ' i +
          ∑ j, matrix N (ξ t₀) i j * D j := by
  have hent : ∀ x y : Fin (N + 1),
      ∃ d, HasDerivAt (fun t => matrix N (ξ t) x y) d t₀ := fun x y =>
    ⟨_, (((hξ' x).pow (y : ℕ)).const_mul (N.choose y : ℝ)).mul
      (((hξ' x).const_sub 1).pow (N - y))⟩
  choose P' hP' using hent
  have hev' : ∀ᶠ t in 𝓝 t₀, matrix N (ξ t) ∈ Matrix.rowStochastic ℝ (Fin (N + 1)) ∧
      (∀ b ∈ (({0, Fin.last N} : Finset (Fin (N + 1))) : Set (Fin (N + 1))),
        matrix N (ξ t) b b = 1) ∧
      ∀ x ∉ (({0, Fin.last N} : Finset (Fin (N + 1))) : Set (Fin (N + 1))),
        ∃ n, ∃ b ∈ (({0, Fin.last N} : Finset (Fin (N + 1))) : Set (Fin (N + 1))),
          0 < (matrix N (ξ t) ^ n) x b := by
    filter_upwards [hev] with t ht
    refine ⟨matrix_mem_rowStochastic ht.mem_Icc, fun b hb => absorbing_pair ht b
      (Finset.mem_coe.mp hb), fun x hx => ?_⟩
    obtain ⟨n, b, hb, hpos⟩ := reaches_pair ht x (fun h => hx (Finset.mem_coe.mpr h))
    exact ⟨n, b, Finset.mem_coe.mpr hb, hpos⟩
  obtain ⟨D, hD, hDB, hDeq⟩ := Matrix.hasDerivAt_limUnder_pow_apply
    (P := fun t => matrix N (ξ t)) (z := Fin.last N) (by simp) hev' hP'
  refine ⟨D, hD, hDB 0 (by simp), hDB _ (by simp), fun i hi0 hiN => ?_⟩
  have hiB : i ∉ (({0, Fin.last N} : Finset (Fin (N + 1))) : Set (Fin (N + 1))) := by
    simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨fun h => by simp [h] at hi0, fun h => by simp [h] at hiN⟩
  rw [hDeq i hiB]
  congr 1
  -- the source term, computed in two ways
  set p := fixationProb N (ξ t₀) with hp
  have h1 : HasDerivAt (fun t => ∑ y, matrix N (ξ t) i y * p y) (∑ y, P' i y * p y) t₀ :=
    HasDerivAt.fun_sum fun y _ => (hP' i y).mul_const (p y)
  have h2 := (ProbabilityTheory.hasDerivAt_sum_binomial_mul N (fun k => p (Fin.ofNat (N + 1) k))
    (ξ t₀ i)).comp t₀ (hξ' i)
  have h2' : HasDerivAt (fun t => ∑ y, matrix N (ξ t) i y * p y)
      ((∑ k ∈ range N, (p (Fin.ofNat (N + 1) (k + 1)) - p (Fin.ofNat (N + 1) k)) *
        (N * ((N - 1).choose k : ℝ) * ξ t₀ i ^ k * (1 - ξ t₀ i) ^ (N - 1 - k))) * ξ' i) t₀ := by
    refine h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
    exact sum_matrix_mul (ξ := ξ t) i p
  exact h1.unique h2'

/-- **The fixation probability depends differentiably on the success probabilities.** Let
`t ↦ ξ t` be a family of success probabilities of binomial chains on `{0, …, N}` that are
absorbing (`MathlibExt.Probability.BinomialChain.IsAbsorbing`) for every `t` near `t₀`, with
`t ↦ ξ t i` differentiable at `t₀` for every state `i`. Then for every state `i`,
`t ↦ fixationProb N (ξ t) i` is differentiable at `t₀`.

Source: T. Chumley, O. Aydogmus, A. Matzavinos and A. Roitershtein, arXiv:1609.00838 (2016),
proof of Corollary 3.7(i), by the implicit function theorem; derived here from the
differentiability of absorption probabilities (`Matrix.hasDerivAt_limUnder_pow_apply`). -/
theorem exists_hasDerivAt_fixationProb {ξ : ℝ → Fin (N + 1) → ℝ} {t₀ : ℝ}
    {ξ' : Fin (N + 1) → ℝ} (hev : ∀ᶠ t in 𝓝 t₀, IsAbsorbing N (ξ t))
    (hξ' : ∀ i, HasDerivAt (fun t => ξ t i) (ξ' i) t₀) (i : Fin (N + 1)) :
    ∃ D, HasDerivAt (fun t => fixationProb N (ξ t) i) D t₀ := by
  obtain ⟨D, hD, -⟩ := exists_hasDerivAt_fixationProb_eq hev hξ'
  exact ⟨D i, hD i⟩

/-- **Raising the success probabilities raises the fixation probability.** Let `t ↦ ξ t` be a
family of success probabilities of binomial chains on `{0, …, N}` that are absorbing
(`MathlibExt.Probability.BinomialChain.IsAbsorbing`) for every `t` near `t₀`, such that
`t ↦ ξ t i` has derivative `ξ' i` at `t₀` for every state `i` and `ξ t₀` is monotone. If
`ξ' k ≥ 0` at every interior state `0 < k < N` and `ξ' k₀ > 0` at some interior state `k₀`, then
at every interior state `i`, `t ↦ fixationProb N (ξ t) i` has a positive derivative at `t₀`.

Source: T. Chumley, O. Aydogmus, A. Matzavinos and A. Roitershtein, arXiv:1609.00838 (2016),
Corollary 3.7(i) and its proof, through a coupling result after G. L. O'Brien, Ann. Probab. 3
(1975), 80–88; derived here without a coupling: the derivatives vanish at `0` and `N` and satisfy
`D i = ξ' i Φ'(ξ i) + ∑_j P(i, j) D j` with `Φ' > 0`
(`ProbabilityTheory.sum_sub_mul_binomial_pos`), so they are superharmonic and lie above `0`
(`Matrix.sum_limUnder_pow_apply_mul_le_of_superharmonic`), and every interior state moves to `k₀`
in one step. -/
theorem exists_hasDerivAt_fixationProb_pos {ξ : ℝ → Fin (N + 1) → ℝ} {t₀ : ℝ}
    {ξ' : Fin (N + 1) → ℝ} (hev : ∀ᶠ t in 𝓝 t₀, IsAbsorbing N (ξ t))
    (hξ' : ∀ i, HasDerivAt (fun t => ξ t i) (ξ' i) t₀) (hmono : Monotone (ξ t₀))
    (hnonneg : ∀ k : Fin (N + 1), 0 < (k : ℕ) → (k : ℕ) < N → 0 ≤ ξ' k)
    {k₀ : Fin (N + 1)} (hk₀0 : 0 < (k₀ : ℕ)) (hk₀N : (k₀ : ℕ) < N) (hk₀ : 0 < ξ' k₀)
    {i : Fin (N + 1)} (hi0 : 0 < (i : ℕ)) (hiN : (i : ℕ) < N) :
    ∃ D, HasDerivAt (fun t => fixationProb N (ξ t) i) D t₀ ∧ 0 < D := by
  have hξ₀ : IsAbsorbing N (ξ t₀) := hev.self_of_nhds
  obtain ⟨D, hD, hD0, hDN, hDeq⟩ := exists_hasDerivAt_fixationProb_eq hev hξ'
  set S : Fin (N + 1) → ℝ := fun k => (∑ m ∈ range N, (fixationProb N (ξ t₀)
      (Fin.ofNat (N + 1) (m + 1)) - fixationProb N (ξ t₀) (Fin.ofNat (N + 1) m)) *
      (N * ((N - 1).choose m : ℝ) * ξ t₀ k ^ m * (1 - ξ t₀ k) ^ (N - 1 - m))) * ξ' k with hS
  have hΦ : ∀ k : Fin (N + 1), 0 < (k : ℕ) → (k : ℕ) < N →
      0 < ∑ m ∈ range N, (fixationProb N (ξ t₀) (Fin.ofNat (N + 1) (m + 1)) -
        fixationProb N (ξ t₀) (Fin.ofNat (N + 1) m)) *
        (N * ((N - 1).choose m : ℝ) * ξ t₀ k ^ m * (1 - ξ t₀ k) ^ (N - 1 - m)) := fun k hk0 hkN =>
    ProbabilityTheory.sum_sub_mul_binomial_pos (fixationProb_ofNat_mono hξ₀ hmono)
      (fixationProb_ofNat_lt hξ₀) (hξ₀.interior k hk0 hkN).1 (hξ₀.interior k hk0 hkN).2
  have hS0 : ∀ k : Fin (N + 1), 0 < (k : ℕ) → (k : ℕ) < N → 0 ≤ S k := fun k hk0 hkN =>
    mul_nonneg (hΦ k hk0 hkN).le (hnonneg k hk0 hkN)
  have hSk₀ : 0 < S k₀ := mul_pos (hΦ k₀ hk₀0 hk₀N) hk₀
  -- the derivatives are nonnegative: they are superharmonic and vanish at `0` and `N`
  have hDnonneg : ∀ x, 0 ≤ D x := by
    intro x
    have key := Matrix.sum_limUnder_pow_apply_mul_le_of_superharmonic
      (matrix_mem_rowStochastic hξ₀.mem_Icc) (absorbing_pair hξ₀) (reaches_pair hξ₀) (u := D)
      (fun y hy => by
        obtain ⟨hy0, hyN⟩ := lt_of_not_mem_pair hy
        have := hDeq y hy0 hyN
        linarith [hS0 y hy0 hyN]) x
    rw [sum_pair hξ₀.zero_ne_last, hD0, hDN, mul_zero, mul_zero, add_zero] at key
    exact key
  have hDk₀ : S k₀ ≤ D k₀ := by
    rw [hDeq k₀ hk₀0 hk₀N]
    have := sum_nonneg fun j (_ : j ∈ univ) => mul_nonneg
      ((matrix_mem_rowStochastic hξ₀.mem_Icc).1 k₀ j) (hDnonneg j)
    linarith
  refine ⟨D i, hD i, ?_⟩
  rw [hDeq i hi0 hiN]
  have hsingle : matrix N (ξ t₀) i k₀ * D k₀ ≤ ∑ j, matrix N (ξ t₀) i j * D j :=
    single_le_sum (f := fun j => matrix N (ξ t₀) i j * D j) (fun j _ => mul_nonneg
      ((matrix_mem_rowStochastic hξ₀.mem_Icc).1 i j) (hDnonneg j)) (mem_univ k₀)
  have hpos : 0 < matrix N (ξ t₀) i k₀ * D k₀ :=
    mul_pos (matrix_pos hξ₀ hi0 hiN k₀) (hSk₀.trans_le hDk₀)
  linarith [hS0 i hi0 hiN]

/-- **Lowering the success probabilities lowers the fixation probability.** Let `t ↦ ξ t` be a
family of success probabilities of binomial chains on `{0, …, N}` that are absorbing
(`MathlibExt.Probability.BinomialChain.IsAbsorbing`) for every `t` near `t₀`, such that
`t ↦ ξ t i` has derivative `ξ' i` at `t₀` for every state `i` and `ξ t₀` is monotone. If
`ξ' k ≤ 0` at every interior state `0 < k < N` and `ξ' k₀ < 0` at some interior state `k₀`, then
at every interior state `i`, `t ↦ fixationProb N (ξ t) i` has a negative derivative at `t₀`.

Source: T. Chumley, O. Aydogmus, A. Matzavinos and A. Roitershtein, arXiv:1609.00838 (2016),
Corollary 3.7(i); derived here from
`MathlibExt.Probability.BinomialChain.exists_hasDerivAt_fixationProb_pos`, applied to the
reflected family `t ↦ ξ (2 t₀ - t)`. -/
theorem exists_hasDerivAt_fixationProb_neg {ξ : ℝ → Fin (N + 1) → ℝ} {t₀ : ℝ}
    {ξ' : Fin (N + 1) → ℝ} (hev : ∀ᶠ t in 𝓝 t₀, IsAbsorbing N (ξ t))
    (hξ' : ∀ i, HasDerivAt (fun t => ξ t i) (ξ' i) t₀) (hmono : Monotone (ξ t₀))
    (hnonpos : ∀ k : Fin (N + 1), 0 < (k : ℕ) → (k : ℕ) < N → ξ' k ≤ 0)
    {k₀ : Fin (N + 1)} (hk₀0 : 0 < (k₀ : ℕ)) (hk₀N : (k₀ : ℕ) < N) (hk₀ : ξ' k₀ < 0)
    {i : Fin (N + 1)} (hi0 : 0 < (i : ℕ)) (hiN : (i : ℕ) < N) :
    ∃ D, HasDerivAt (fun t => fixationProb N (ξ t) i) D t₀ ∧ D < 0 := by
  -- the reflected family `t ↦ ξ (2 t₀ - t)` raises the success probabilities where `ξ` lowers them
  have hr : HasDerivAt (fun t : ℝ => 2 * t₀ - t) (-1) t₀ := by
    simpa using (hasDerivAt_id t₀).const_sub (2 * t₀)
  have hr₀ : 2 * t₀ - t₀ = t₀ := by ring
  have hc : Tendsto (fun t : ℝ => 2 * t₀ - t) (𝓝 t₀) (𝓝 t₀) := by
    simpa [hr₀] using hr.continuousAt.tendsto
  have hη' : ∀ k, HasDerivAt (fun t => ξ (2 * t₀ - t) k) (-ξ' k) t₀ := fun k => by
    have h := (hξ' k).comp_of_eq t₀ hr hr₀.symm
    rw [mul_neg_one] at h
    exact h
  obtain ⟨D, hD, hDpos⟩ := exists_hasDerivAt_fixationProb_pos (ξ := fun t => ξ (2 * t₀ - t))
    (hc.eventually hev) hη' (by simpa only [hr₀] using hmono)
    (fun k hk0 hkN => neg_nonneg.mpr (hnonpos k hk0 hkN)) hk₀0 hk₀N (neg_pos.mpr hk₀) hi0 hiN
  refine ⟨-D, ?_, neg_neg_of_pos hDpos⟩
  have h := hD.comp_of_eq t₀ hr hr₀.symm
  rw [mul_neg_one] at h
  convert h using 2 with t
  simp only [Function.comp_apply, sub_sub_cancel]

end MathlibExt.Probability.BinomialChain
