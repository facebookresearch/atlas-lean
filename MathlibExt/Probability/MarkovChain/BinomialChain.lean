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
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Binomial chains: Moran's bounds, monotonicity and smooth dependence on the parameters

A *binomial chain* on the states `{0, 1, …, N}` (`Fin (N + 1)`) with success probabilities
`ξ : Fin (N + 1) → ℝ` moves from state `i` to a state drawn from the binomial law `Bin(N, ξ i)`
(`MathlibExt.Probability.BinomialChain.matrix`): the next generation of a Wright–Fisher population
of `N` individuals in which each offspring independently has the first type with probability
`ξ i`. When `ξ 0 = 0`, `ξ N = 1` and `0 < ξ i < 1` at the interior states
(`MathlibExt.Probability.BinomialChain.IsAbsorbing`), the states `0` and `N` absorb and every
interior state reaches `N` in one step, and `fixationProb N ξ i` is the probability that the chain
started at `i` is absorbed at `N`.

Comparison with the constant-selection chains of Moran (1960): if `i / (i + (N - i) γ) ≤ ξ i` at
the interior states, for some `0 < γ < 1`, the generating-function bound
`E[ρ^{X'} | X = i] = (1 - ξ i + ξ i ρ)^N ≤ ρ^i` holds with `ρ = e^{-2(1-γ)}`, so
`(1 - ρ^j) / (1 - ρ^N)` is subharmonic and lies below the fixation probability; symmetrically
`ξ i ≤ i / (i + (N - i) α)`, `0 < α < 1`, gives the upper bound `(1 - θ^i) / (1 - θ^N)` with
`θ = e^{-2(1-α)/α}`. The one-step bounds come from the concavity of `t ↦ t e^{-2t}` on
`(-∞, 1]` and the convexity of `t ↦ t e^{-2t/α}` on `[α, ∞)`.

## Main results

* `MathlibExt.Probability.BinomialChain.matrix`,
  `MathlibExt.Probability.BinomialChain.fixationProb`,
  `MathlibExt.Probability.BinomialChain.IsAbsorbing`: the chain, its fixation probability and the
  conditions under which `0` and `N` absorb.
* `MathlibExt.Probability.BinomialChain.sum_matrix_mul_pow`: the generating function of a row.
* `Real.concaveOn_mul_exp_neg_mul`, `Real.convexOn_mul_exp_neg_mul`: `t ↦ t e^{-k t}` is concave
  on `(-∞, 2 / k]` and convex on `[2 / k, ∞)` for `k > 0`.
* `MathlibExt.Probability.BinomialChain.moran_lower_ineq`,
  `MathlibExt.Probability.BinomialChain.moran_upper_ineq`: Moran's inequalities in the frequency
  `u = i / N`.
* `MathlibExt.Probability.BinomialChain.one_sub_pow_div_le_fixationProb`,
  `MathlibExt.Probability.BinomialChain.fixationProb_le_one_sub_pow_div`: Moran's bounds for the
  fixation probability.

## References

* P. A. P. Moran, *The survival of a mutant gene under selection. II*, J. Austral. Math. Soc. 1
  (1960), 485–491 (the bounds for the Wright–Fisher chain with constant selection).
* T. Chumley, O. Aydogmus, A. Matzavinos and A. Roitershtein, *Moran-type bounds for the fixation
  probability in a frequency-dependent Wright–Fisher model*, arXiv:1609.00838 (2016), Lemma 3.3
  and Theorem 3.4; published in J. Math. Biol. 76 (2018), 1–35.
-/

@[expose] public section

open Finset Filter Topology Real

namespace Real

/-- **`t e^{-k t}` is concave left of its inflection point.** For `k > 0`, the function
`t ↦ t e^{-k t}` is concave on `(-∞, 2 / k]`.

Source: derived here; its second derivative `k e^{-k t} (k t - 2)` is nonpositive there. -/
theorem concaveOn_mul_exp_neg_mul {k : ℝ} (hk : 0 < k) :
    ConcaveOn ℝ (Set.Iic (2 / k)) fun t => t * exp (-(k * t)) := by
  have hlin : ∀ t, HasDerivAt (fun t : ℝ => -(k * t)) (-k) t := fun t => by
    simpa using ((hasDerivAt_id' t).const_mul k).fun_neg
  have hd1 : ∀ t, HasDerivAt (fun t => t * exp (-(k * t))) (exp (-(k * t)) * (1 - k * t)) t := by
    intro t
    convert (hasDerivAt_id' t).fun_mul (hlin t).exp using 1
    ring
  have hd2 : ∀ t, HasDerivAt (fun t => exp (-(k * t)) * (1 - k * t))
      (k * exp (-(k * t)) * (k * t - 2)) t := by
    intro t
    convert (hlin t).exp.fun_mul (((hasDerivAt_id' t).const_mul k).const_sub 1) using 1
    ring
  refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Iic _)
    (fun t _ => (hd1 t).continuousAt.continuousWithinAt) (fun t _ => (hd1 t).hasDerivWithinAt)
    (fun t _ => (hd2 t).hasDerivWithinAt) fun t ht => ?_
  rw [interior_Iic, Set.mem_Iio, lt_div_iff₀ hk] at ht
  have := exp_pos (-(k * t))
  have : 0 < k * exp (-(k * t)) := mul_pos hk this
  nlinarith

/-- **`t e^{-k t}` is convex right of its inflection point.** For `k > 0`, the function
`t ↦ t e^{-k t}` is convex on `[2 / k, ∞)`.

Source: derived here; its second derivative `k e^{-k t} (k t - 2)` is nonnegative there. -/
theorem convexOn_mul_exp_neg_mul {k : ℝ} (hk : 0 < k) :
    ConvexOn ℝ (Set.Ici (2 / k)) fun t => t * exp (-(k * t)) := by
  have hlin : ∀ t, HasDerivAt (fun t : ℝ => -(k * t)) (-k) t := fun t => by
    simpa using ((hasDerivAt_id' t).const_mul k).fun_neg
  have hd1 : ∀ t, HasDerivAt (fun t => t * exp (-(k * t))) (exp (-(k * t)) * (1 - k * t)) t := by
    intro t
    convert (hasDerivAt_id' t).fun_mul (hlin t).exp using 1
    ring
  have hd2 : ∀ t, HasDerivAt (fun t => exp (-(k * t)) * (1 - k * t))
      (k * exp (-(k * t)) * (k * t - 2)) t := by
    intro t
    convert (hlin t).exp.fun_mul (((hasDerivAt_id' t).const_mul k).const_sub 1) using 1
    ring
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Ici _)
    (fun t _ => (hd1 t).continuousAt.continuousWithinAt) (fun t _ => (hd1 t).hasDerivWithinAt)
    (fun t _ => (hd2 t).hasDerivWithinAt) fun t ht => ?_
  rw [interior_Ici, Set.mem_Ioi, div_lt_iff₀ hk] at ht
  have := exp_pos (-(k * t))
  have : 0 < k * exp (-(k * t)) := mul_pos hk this
  nlinarith

end Real

namespace MathlibExt.Probability.BinomialChain

/-- **Transition matrix of a binomial chain.** On the states `{0, …, N}` (`Fin (N + 1)`), with
success probabilities `ξ : Fin (N + 1) → ℝ`, the entry from `i` to `j` is
`C(N, j) (ξ i)^j (1 - ξ i)^(N - j)`. It is defined for every real `ξ`; when `0 ≤ ξ i ≤ 1` its row
`i` is the binomial law `Bin(N, ξ i)`, and the matrix is stochastic
(`MathlibExt.Probability.BinomialChain.matrix_mem_rowStochastic`). -/
noncomputable def matrix (N : ℕ) (ξ : Fin (N + 1) → ℝ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  fun i j => (N.choose j : ℝ) * ξ i ^ (j : ℕ) * (1 - ξ i) ^ (N - j)

/-- **Fixation probability of a binomial chain.** For a binomial chain on `{0, …, N}` with success
probabilities `ξ`, the limit `limUnder atTop fun n => Pⁿ(i, N)` of the `n`-step transition
weights from `i` to `N` of `P = matrix N ξ`. When `ξ` satisfies
`MathlibExt.Probability.BinomialChain.IsAbsorbing`, `P` is stochastic, `N` absorbs, `Pⁿ(i, N)`
converges, and the limit is the probability that the chain started at `i` is absorbed at `N`. -/
noncomputable def fixationProb (N : ℕ) (ξ : Fin (N + 1) → ℝ) (i : Fin (N + 1)) : ℝ :=
  limUnder atTop fun n => (matrix N ξ ^ n) i (Fin.last N)

/-- **Absorbing binomial chain.** The success probabilities `ξ : Fin (N + 1) → ℝ` of a binomial
chain on `{0, …, N}` satisfy `ξ 0 = 0`, `ξ N = 1` and `0 < ξ i < 1` for every interior state
`0 < i < N`; then the chain is stochastic, `0` and `N` absorb, and every interior state moves to
every state with positive probability. -/
structure IsAbsorbing (N : ℕ) (ξ : Fin (N + 1) → ℝ) : Prop where
  zero : ξ 0 = 0
  last : ξ (Fin.last N) = 1
  interior : ∀ i : Fin (N + 1), 0 < (i : ℕ) → (i : ℕ) < N → 0 < ξ i ∧ ξ i < 1

variable {N : ℕ} {ξ : Fin (N + 1) → ℝ}

theorem matrix_apply (i j : Fin (N + 1)) :
    matrix N ξ i j = (N.choose j : ℝ) * ξ i ^ (j : ℕ) * (1 - ξ i) ^ (N - j) := rfl

-- An absorbing binomial chain has at least two states.
theorem IsAbsorbing.one_le (hξ : IsAbsorbing N ξ) : 1 ≤ N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have h0 := hξ.zero
    have h1 := hξ.last
    rw [show (Fin.last 0 : Fin 1) = 0 from rfl, h0] at h1
    exact absurd h1 zero_ne_one
  · exact hN

-- The success probabilities of an absorbing binomial chain lie in `[0, 1]`.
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
theorem lt_of_not_mem_pair {i : Fin (N + 1)} (hi : i ∉ ({0, Fin.last N} : Finset (Fin (N + 1)))) :
    0 < (i : ℕ) ∧ (i : ℕ) < N := by
  simp only [mem_insert, mem_singleton, not_or] at hi
  refine ⟨Nat.pos_of_ne_zero fun h => hi.1 (Fin.ext h), lt_of_le_of_ne (Nat.lt_succ_iff.mp i.2)
    fun h => hi.2 (Fin.ext (by simp [h]))⟩

/-- **Generating function of a row of a binomial chain.** For every real `x`,
`∑_j P(i, j) x^j = (1 - ξ i + ξ i x)^N` for `P = matrix N ξ`; for `0 ≤ ξ i ≤ 1` this is
`E[x^{X'}]` for `X' ∼ Bin(N, ξ i)`.

Source: the binomial theorem (`ProbabilityTheory.sum_binomial_mul_pow`). -/
theorem sum_matrix_mul_pow (i : Fin (N + 1)) (x : ℝ) :
    ∑ j, matrix N ξ i j * x ^ (j : ℕ) = (1 - ξ i + ξ i * x) ^ N := by
  rw [← ProbabilityTheory.sum_binomial_mul_pow, ← Fin.sum_univ_eq_sum_range
    (fun k => (N.choose k : ℝ) * ξ i ^ k * (1 - ξ i) ^ (N - k) * x ^ k)]
  rfl

-- A row of a binomial chain against a function of the states, as a sum over `0, …, N`.
theorem sum_matrix_mul (i : Fin (N + 1)) (v : Fin (N + 1) → ℝ) :
    ∑ j, matrix N ξ i j * v j =
      ∑ k ∈ range (N + 1),
        (N.choose k : ℝ) * ξ i ^ k * (1 - ξ i) ^ (N - k) * v (Fin.ofNat (N + 1) k) := by
  rw [← Fin.sum_univ_eq_sum_range
    (fun k => (N.choose k : ℝ) * ξ i ^ k * (1 - ξ i) ^ (N - k) * v (Fin.ofNat (N + 1) k))]
  exact sum_congr rfl fun j _ => by rw [Fin.ofNat_val_eq_self]; rfl

-- The rows of a binomial chain sum to one, for every real `ξ`.
theorem sum_matrix (i : Fin (N + 1)) : ∑ j, matrix N ξ i j = 1 := by
  have h := sum_matrix_mul_pow (ξ := ξ) i 1
  simp only [one_pow, mul_one, sub_add_cancel] at h
  exact h

/-- **A binomial chain is stochastic.** If `0 ≤ ξ i ≤ 1` for every state `i`, then `matrix N ξ`
is a stochastic matrix.

Source: the binomial theorem; derived here. -/
theorem matrix_mem_rowStochastic (hξ : ∀ i, ξ i ∈ Set.Icc 0 1) :
    matrix N ξ ∈ Matrix.rowStochastic ℝ (Fin (N + 1)) := by
  refine Matrix.mem_rowStochastic_iff_sum.mpr ⟨fun i j => ?_, fun i => sum_matrix i⟩
  have h0 := (hξ i).1
  have h1 := sub_nonneg.mpr (hξ i).2
  rw [matrix_apply]
  positivity

theorem matrix_zero_zero (h0 : ξ 0 = 0) : matrix N ξ 0 0 = 1 := by
  simp [matrix_apply, h0]

theorem matrix_last_last (h1 : ξ (Fin.last N) = 1) : matrix N ξ (Fin.last N) (Fin.last N) = 1 := by
  simp [matrix_apply, h1]

theorem matrix_apply_last (i : Fin (N + 1)) : matrix N ξ i (Fin.last N) = ξ i ^ N := by
  simp [matrix_apply]

-- From an interior state, a binomial chain moves to every state with positive probability.
theorem matrix_pos (hξ : IsAbsorbing N ξ) {i : Fin (N + 1)} (hi0 : 0 < (i : ℕ)) (hiN : (i : ℕ) < N)
    (j : Fin (N + 1)) : 0 < matrix N ξ i j := by
  obtain ⟨h0, h1⟩ := hξ.interior i hi0 hiN
  have hc : (0 : ℝ) < N.choose j := Nat.cast_pos.mpr (Nat.choose_pos (Nat.lt_succ_iff.mp j.2))
  have h1' : 0 < 1 - ξ i := sub_pos.mpr h1
  rw [matrix_apply]
  positivity

-- For an absorbing binomial chain, `{0, N}` is a set of absorbing states that every other state
-- reaches.
theorem absorbing_pair (hξ : IsAbsorbing N ξ) :
    ∀ b ∈ ({0, Fin.last N} : Finset (Fin (N + 1))), matrix N ξ b b = 1 := by
  intro b hb
  simp only [mem_insert, mem_singleton] at hb
  rcases hb with rfl | rfl
  · exact matrix_zero_zero hξ.zero
  · exact matrix_last_last hξ.last

theorem reaches_pair (hξ : IsAbsorbing N ξ) :
    ∀ x ∉ ({0, Fin.last N} : Finset (Fin (N + 1))),
      ∃ n, ∃ b ∈ ({0, Fin.last N} : Finset (Fin (N + 1))), 0 < (matrix N ξ ^ n) x b := by
  intro x hx
  obtain ⟨hx0, hxN⟩ := lt_of_not_mem_pair hx
  exact ⟨1, Fin.last N, by simp, by rw [pow_one]; exact matrix_pos hξ hx0 hxN _⟩

-- `0` and `N` are distinct states of an absorbing binomial chain.
theorem IsAbsorbing.zero_ne_last (hξ : IsAbsorbing N ξ) : (0 : Fin (N + 1)) ≠ Fin.last N := by
  intro h
  have := congrArg Fin.val h
  simp only [Fin.val_zero, Fin.val_last] at this
  exact absurd hξ.one_le (by omega)

/-! ### Fixation probabilities -/

theorem fixationProb_last (hξ : IsAbsorbing N ξ) : fixationProb N ξ (Fin.last N) = 1 :=
  Matrix.limUnder_pow_apply_self_of_absorbing (matrix_mem_rowStochastic hξ.mem_Icc)
    (matrix_last_last hξ.last)

theorem fixationProb_zero (hξ : IsAbsorbing N ξ) : fixationProb N ξ 0 = 0 :=
  Matrix.limUnder_pow_apply_eq_zero_of_absorbing (matrix_mem_rowStochastic hξ.mem_Icc)
    (matrix_zero_zero hξ.zero) hξ.zero_ne_last

theorem fixationProb_nonneg (hξ : IsAbsorbing N ξ) (i : Fin (N + 1)) : 0 ≤ fixationProb N ξ i :=
  Matrix.limUnder_pow_apply_nonneg (matrix_mem_rowStochastic hξ.mem_Icc) (matrix_last_last hξ.last)
    i

theorem fixationProb_le_one (hξ : IsAbsorbing N ξ) (i : Fin (N + 1)) : fixationProb N ξ i ≤ 1 :=
  Matrix.limUnder_pow_apply_le_one (matrix_mem_rowStochastic hξ.mem_Icc)
    (matrix_last_last hξ.last) i

-- The `n`-step transition weights to `N` converge to the fixation probability.
theorem tendsto_pow_apply_last (hξ : IsAbsorbing N ξ) (i : Fin (N + 1)) :
    Tendsto (fun n => (matrix N ξ ^ n) i (Fin.last N)) atTop (𝓝 (fixationProb N ξ i)) :=
  Matrix.tendsto_pow_apply_of_absorbing (matrix_mem_rowStochastic hξ.mem_Icc)
    (matrix_last_last hξ.last) i

-- The fixation probability solves the first-step equations at every state.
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
`γ + (e^{-2(1-γ)} - γ) u ≤ (γ + (1 - γ) u) e^{-2(1-γ) u}`. Dividing by `γ + (1 - γ) u`, it says
`1 - (1 - ρ) u / (u + γ (1 - u)) ≤ ρ^u` for `ρ = e^{-2(1-γ)}`.

Source: P. A. P. Moran, J. Austral. Math. Soc. 1 (1960), 485–491, p. 488; T. Chumley,
O. Aydogmus, A. Matzavinos and A. Roitershtein, arXiv:1609.00838 (2016), inequality (5.1) in the
proof of Lemma 3.3. Derived here from the concavity of `t ↦ t e^{-2t}` on `(-∞, 1]`
(`Real.concaveOn_mul_exp_neg_mul`) between `γ` and `1`. -/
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
`(α + (1 - α) u) e^{-2(1-α) u / α} ≤ α + (e^{-2(1-α)/α} - α) u`. Dividing by `α + (1 - α) u`, it
says `θ^u ≤ 1 - (1 - θ) u / (u + α (1 - u))` for `θ = e^{-2(1-α)/α}`.

Source: P. A. P. Moran, J. Austral. Math. Soc. 1 (1960), 485–491, p. 488; T. Chumley,
O. Aydogmus, A. Matzavinos and A. Roitershtein, arXiv:1609.00838 (2016), inequality (5.2) in the
proof of Lemma 3.3. Derived here from the convexity of `t ↦ t e^{-2t/α}` on `[α, ∞)`
(`Real.convexOn_mul_exp_neg_mul`) between `α` and `1`. -/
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

-- The selection envelope `i / (i + (N - i) γ)` in terms of the frequency `u = i / N`.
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
Theorem 3.4 (lower bound), and P. A. P. Moran, J. Austral. Math. Soc. 1 (1960), 485–491, for
constant selection; derived here without optional stopping, by comparing the subharmonic function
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
Theorem 3.4 (upper bound), and P. A. P. Moran, J. Austral. Math. Soc. 1 (1960), 485–491, for
constant selection; derived here without optional stopping, by comparing the superharmonic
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

end MathlibExt.Probability.BinomialChain
