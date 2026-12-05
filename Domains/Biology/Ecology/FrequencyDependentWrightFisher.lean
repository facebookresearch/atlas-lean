/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.MarkovChain.BinomialChain
public import Domains.Biology.PopulationGenetics.Moran
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Moran-type bounds for the frequency-dependent Wright–Fisher game

Two strategies `A` and `B` play a symmetric `2 × 2` game with payoffs `a` (`A` against `A`), `b`
(`A` against `B`), `c` (`B` against `A`) and `d` (`B` against `B`). In a population of `N`
individuals of which `i` play `A`, the fitnesses with selection parameter `w` are

* `f_N(i) = 1 - w + w (a (i - 1) + b (N - i)) / (N - 1)` (`fitA`),
* `g_N(i) = 1 - w + w (c i + d (N - i - 1)) / (N - 1)` (`fitB`),

and the frequency-dependent Wright–Fisher chain of Imhof and Nowak moves from `i` to a state drawn
from `Bin(N, ξ_N(i))`, `ξ_N(i) = i f_N(i) / (i f_N(i) + (N - i) g_N(i))` (`xi`): the binomial
chain `MathlibExt.Probability.BinomialChain.matrix` with these success probabilities. For
positive payoffs, `w ∈ [0, 1]` and `N ≥ 2` it is absorbing at `0` and `N`, and `fixationProb`
is the probability `p_N(i)` that strategy `A` fixes from `i` individuals.

Under the standing assumption of strong selection for `A` (`StrongSelection`): there are
`N₀ ≥ 2` and `0 < α ≤ γ < 1` with `α ≤ g_N(i) / f_N(i) ≤ γ` for all `N ≥ N₀` and `1 ≤ i ≤ N - 1`,
and for positive payoffs and `0 ≤ w ≤ 1`, at every `N ≥ N₀` the success probabilities lie between
those of the Wright–Fisher chains whose second type has constant relative fitness `γ` and `α`,
and Moran's bounds for binomial chains give the sandwich
`(1 - ρ^i) / (1 - ρ^N) ≤ p_N(i) ≤ (1 - θ^i) / (1 - θ^N)`, `ρ = e^{-2(1-γ)}`,
`θ = e^{-2(1-α)/α}`, between two fixation probabilities of the Moran process with constant
fitness (`MathlibExt.Biology.PopulationGenetics.Moran.moranFixation`).

## Main results

* `fitA`, `fitB`, `xi`, `fixationProb`: the model.
* `StrongSelection`: the standing assumption.
* `moranTypeBounds_frequencyDependentWrightFisher`: for `N ≥ 2`, positive payoffs and
  `0 ≤ w ≤ 1` the chain is absorbing; at `w = 0` the standing assumption fails; for positive
  payoffs and `0 < w ≤ 1` strict dominance of `A` (`a > c`, `b > d`) gives it; and for positive
  payoffs, `0 ≤ w ≤ 1` and the standing assumption: the Moran-type sandwich for `N ≥ N₀`, its
  form as Moran fixation probabilities, its large-population consequences, strict monotonicity in
  the initial state for `N ≥ N₀`, and, at points with `w < 1`, `c < a` and `d < b`, the signs of
  the partial derivatives in the payoffs and the selection parameter for `N ≥ N₀`.

Supporting results, for `N ≥ 2`, positive payoffs and `0 ≤ w ≤ 1` (and `w > 0` for the
derivatives): `isAbsorbing`, `strictMono_xi` and `strictMono_fixationProb`, which needs no
standing assumption; `fixationProb_mem_bounds`, the sandwich at a single `N` whose interior
fitness ratios lie in `[α, γ]`; and `exists_hasDerivAt_fixationProb_a`, `_b`, `_c`, `_d`, the
partial derivatives in the payoffs with their signs at every such point and every `N ≥ 2`
(`N ≥ 3` for `a` and `d`), and `exists_hasDerivAt_fixationProb_w`, the partial derivative in `w`
for `0 < w < 1`, positive when `g_N < f_N` at every interior state.

## References

* T. Chumley, O. Aydogmus, A. Matzavinos and A. Roitershtein, *Moran-type bounds for the fixation
  probability in a frequency-dependent Wright–Fisher model*, arXiv:1609.00838 (2016), Section 2
  (the model and Assumption 2.1), Lemma 3.3, Theorem 3.4 and Corollary 3.7; published in
  J. Math. Biol. 76 (2018), 1–35.
* L. A. Imhof and M. A. Nowak, *Evolutionary game dynamics in a Wright–Fisher process*, J. Math.
  Biol. 52 (2006), 667–681 (the model).
-/

@[expose] public section

open Finset Filter Topology Real
open MathlibExt.Probability

namespace Domains.Biology.Ecology.FrequencyDependentWrightFisher

/-- **Fitness of strategy `A` in the frequency-dependent Wright–Fisher game.** For a population of
`N` individuals of which `i` play `A`, payoffs `a` (`A` against `A`) and `b` (`A` against `B`) and
selection parameter `w`, `f_N(i) = 1 - w + w π_A(i)` with
`π_A(i) = (a (i - 1) + b (N - i)) / (N - 1)`, the mean payoff of an `A` individual in a game with
one of the `N - 1` other individuals chosen uniformly. It is defined for all real inputs, with
Lean's convention `x / 0 = 0` at `N = 1`; the model uses `N ≥ 2` and `w ∈ [0, 1]`.

Source: T. Chumley, O. Aydogmus, A. Matzavinos and A. Roitershtein, arXiv:1609.00838 (2016),
Section 2; L. A. Imhof and M. A. Nowak, J. Math. Biol. 52 (2006), 667–681. -/
noncomputable def fitA (N : ℕ) (a b w : ℝ) (i : ℕ) : ℝ :=
  1 - w + w * ((a * ((i : ℝ) - 1) + b * ((N : ℝ) - i)) / ((N : ℝ) - 1))

/-- **Fitness of strategy `B` in the frequency-dependent Wright–Fisher game.** For a population of
`N` individuals of which `i` play `A`, payoffs `c` (`B` against `A`) and `d` (`B` against `B`) and
selection parameter `w`, `g_N(i) = 1 - w + w π_B(i)` with
`π_B(i) = (c i + d (N - i - 1)) / (N - 1)`, the mean payoff of a `B` individual in a game with one
of the `N - 1` other individuals chosen uniformly. It is defined for all real inputs, with Lean's
convention `x / 0 = 0` at `N = 1`; the model uses `N ≥ 2` and `w ∈ [0, 1]`.

Source: T. Chumley, O. Aydogmus, A. Matzavinos and A. Roitershtein, arXiv:1609.00838 (2016),
Section 2; L. A. Imhof and M. A. Nowak, J. Math. Biol. 52 (2006), 667–681. -/
noncomputable def fitB (N : ℕ) (c d w : ℝ) (i : ℕ) : ℝ :=
  1 - w + w * ((c * (i : ℝ) + d * ((N : ℝ) - i - 1)) / ((N : ℝ) - 1))

/-- **Success probability of the frequency-dependent Wright–Fisher chain.** For a population of
`N` individuals of which `i` play `A`, `ξ_N(i) = i f_N(i) / (i f_N(i) + (N - i) g_N(i))`, where
`f_N = fitA` and `g_N = fitB`. It is defined for all real inputs, with Lean's convention
`x / 0 = 0`. In the model the next generation is drawn from `Bin(N, ξ_N(i))`: each of its `N`
individuals plays `A` independently with probability `ξ_N(i)`.

Source: T. Chumley, O. Aydogmus, A. Matzavinos and A. Roitershtein, arXiv:1609.00838 (2016),
Section 2; L. A. Imhof and M. A. Nowak, J. Math. Biol. 52 (2006), 667–681. -/
noncomputable def xi (N : ℕ) (a b c d w : ℝ) (i : ℕ) : ℝ :=
  (i : ℝ) * fitA N a b w i / ((i : ℝ) * fitA N a b w i + ((N : ℝ) - i) * fitB N c d w i)

/-- **Fixation probability of strategy `A` in the frequency-dependent Wright–Fisher game.** For
`i : Fin (N + 1)`, `p_N(i) = MathlibExt.Probability.BinomialChain.fixationProb N ξ i` for the
success probabilities `ξ j = ξ_N(j)` (`xi`): the limit as `n → ∞` of the `n`-step transition
weight from `i` to `N` of the binomial chain that moves from `j` to `Bin(N, ξ_N(j))`, the
frequency-dependent Wright–Fisher chain. When this chain is absorbing
(`MathlibExt.Probability.BinomialChain.IsAbsorbing`), it is the probability that strategy `A`
fixes, starting from `i` individuals playing `A`.

Source: T. Chumley, O. Aydogmus, A. Matzavinos and A. Roitershtein, arXiv:1609.00838 (2016),
Section 2 (the fixation probability `p_N(i)`). -/
noncomputable def fixationProb (N : ℕ) (a b c d w : ℝ) (i : Fin (N + 1)) : ℝ :=
  BinomialChain.fixationProb N (fun j => xi N a b c d w j) i

/-- **Strong selection for strategy `A` in the frequency-dependent Wright–Fisher game.** The
standing assumption on the payoffs `a, b, c, d`, the selection parameter `w` and constants `N₀`,
`α`, `γ`: `N₀ ≥ 2`, `0 < α ≤ γ < 1`, and `α ≤ g_N(i) / f_N(i) ≤ γ` for every `N ≥ N₀` and every
`1 ≤ i ≤ N - 1`, where `f_N = fitA` and `g_N = fitB`.

Source: T. Chumley, O. Aydogmus, A. Matzavinos and A. Roitershtein, arXiv:1609.00838 (2016),
Assumption 2.1. -/
def StrongSelection (a b c d w : ℝ) (N₀ : ℕ) (α γ : ℝ) : Prop :=
  2 ≤ N₀ ∧ 0 < α ∧ α ≤ γ ∧ γ < 1 ∧
    ∀ N, N₀ ≤ N → ∀ i, 1 ≤ i → i < N →
      α ≤ fitB N c d w i / fitA N a b w i ∧ fitB N c d w i / fitA N a b w i ≤ γ

/-! ### Positivity and absorption -/

-- `1 - w + w p > 0` for `w ∈ [0, 1]` and `p > 0`.
private theorem one_sub_add_mul_pos {w p : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hp : 0 < p) :
    0 < 1 - w + w * p := by
  rcases le_total p 1 with h | h
  · nlinarith [mul_nonneg hw0 hp.le, mul_nonneg (sub_nonneg.mpr hw1) (sub_nonneg.mpr h)]
  · nlinarith [mul_nonneg hw0 (sub_nonneg.mpr h)]

variable {N : ℕ} {a b c d w : ℝ}

-- For `N ≥ 2`, `a, b > 0` and `0 ≤ w ≤ 1`, the fitness of `A` is positive at the states
-- `1 ≤ i ≤ N`.
theorem fitA_pos (hN : 2 ≤ N) (ha : 0 < a) (hb : 0 < b) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) {i : ℕ}
    (hi1 : 1 ≤ i) (hiN : i ≤ N) : 0 < fitA N a b w i := by
  have hM : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hi1' : (0 : ℝ) ≤ (i : ℝ) - 1 := by
    have : (1 : ℝ) ≤ i := by exact_mod_cast hi1
    linarith
  have hiN' : (0 : ℝ) ≤ (N : ℝ) - i := by
    have : (i : ℝ) ≤ N := by exact_mod_cast hiN
    linarith
  have hnum : 0 < a * ((i : ℝ) - 1) + b * ((N : ℝ) - i) := by
    nlinarith [mul_le_mul_of_nonneg_right (min_le_left a b) hi1',
      mul_le_mul_of_nonneg_right (min_le_right a b) hiN', lt_min ha hb]
  exact one_sub_add_mul_pos hw0 hw1 (div_pos hnum hM)

-- For `N ≥ 2`, `c, d > 0` and `0 ≤ w ≤ 1`, the fitness of `B` is positive at the states
-- `0 ≤ i ≤ N - 1`.
theorem fitB_pos (hN : 2 ≤ N) (hc : 0 < c) (hd : 0 < d) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) {i : ℕ}
    (hiN : i < N) : 0 < fitB N c d w i := by
  have hM : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hi0 : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
  have hiN' : (0 : ℝ) ≤ (N : ℝ) - i - 1 := by
    have : (i : ℝ) + 1 ≤ N := by exact_mod_cast hiN
    linarith
  have hnum : 0 < c * (i : ℝ) + d * ((N : ℝ) - i - 1) := by
    nlinarith [mul_le_mul_of_nonneg_right (min_le_left c d) hi0,
      mul_le_mul_of_nonneg_right (min_le_right c d) hiN', lt_min hc hd]
  exact one_sub_add_mul_pos hw0 hw1 (div_pos hnum hM)

theorem xi_zero : xi N a b c d w 0 = 0 := by simp [xi]

theorem xi_self (hN : 2 ≤ N) (ha : 0 < a) (hb : 0 < b) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    xi N a b c d w N = 1 := by
  have hf := fitA_pos hN ha hb hw0 hw1 (by omega : 1 ≤ N) le_rfl (a := a)
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  simp only [xi, sub_self, zero_mul, add_zero]
  exact div_self (mul_pos hN0 hf).ne'

-- For `N ≥ 2`, positive payoffs and `0 ≤ w ≤ 1`, the success probability at an interior state
-- `1 ≤ i ≤ N - 1` lies in `(0, 1)`.
theorem xi_mem_Ioo (hN : 2 ≤ N) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hw0 : 0 ≤ w) (hw1 : w ≤ 1) {i : ℕ} (hi0 : 0 < i) (hiN : i < N) :
    0 < xi N a b c d w i ∧ xi N a b c d w i < 1 := by
  have hf := fitA_pos hN ha hb hw0 hw1 hi0 hiN.le
  have hg := fitB_pos hN hc hd hw0 hw1 hiN
  have hi : (0 : ℝ) < i := by exact_mod_cast hi0
  have hNi : (0 : ℝ) < (N : ℝ) - i := by
    have : (i : ℝ) < N := by exact_mod_cast hiN
    linarith
  have hnum : 0 < (i : ℝ) * fitA N a b w i := mul_pos hi hf
  have hrest : 0 < ((N : ℝ) - i) * fitB N c d w i := mul_pos hNi hg
  refine ⟨div_pos hnum (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩

-- For positive payoffs, `w ∈ [0, 1]` and `N ≥ 2` the binomial chain with success probabilities
-- `ξ_N` is absorbing.
theorem isAbsorbing (hN : 2 ≤ N) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hw0 : 0 ≤ w) (hw1 : w ≤ 1) : BinomialChain.IsAbsorbing N fun j => xi N a b c d w j where
  zero := by simp [xi_zero]
  last := by simp [xi_self hN ha hb hw0 hw1]
  interior := fun i hi0 hiN => xi_mem_Ioo hN ha hb hc hd hw0 hw1 hi0 hiN

/-! ### Comparison with constant selection -/

-- The success probability in terms of the fitness ratio `g_N(i) / f_N(i)`, when `f_N(i) ≠ 0`.
theorem xi_eq_ratio {i : ℕ} (hf : fitA N a b w i ≠ 0) :
    xi N a b c d w i = (i : ℝ) / (i + ((N : ℝ) - i) * (fitB N c d w i / fitA N a b w i)) := by
  have hden : (i : ℝ) + ((N : ℝ) - i) * (fitB N c d w i / fitA N a b w i) =
      ((i : ℝ) * fitA N a b w i + ((N : ℝ) - i) * fitB N c d w i) / fitA N a b w i := by
    field_simp
  rw [xi, hden, div_div_eq_mul_div]

-- For `N ≥ 2`, positive payoffs, `0 ≤ w ≤ 1` and an interior state `1 ≤ i ≤ N - 1`, a fitness
-- ratio `g_N(i) / f_N(i) ≤ γ` bounds the success probability from below by that of the
-- Wright–Fisher chain with constant fitness ratio `γ`.
theorem le_xi_of_ratio_le (hN : 2 ≤ N) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hw0 : 0 ≤ w) (hw1 : w ≤ 1) {i : ℕ} (hi0 : 0 < i) (hiN : i < N) {γ : ℝ}
    (hγ : fitB N c d w i / fitA N a b w i ≤ γ) :
    (i : ℝ) / (i + ((N : ℝ) - i) * γ) ≤ xi N a b c d w i := by
  have hf := fitA_pos hN ha hb hw0 hw1 hi0 hiN.le
  have hg := fitB_pos hN hc hd hw0 hw1 hiN
  have hi : (0 : ℝ) < i := by exact_mod_cast hi0
  have hNi : (0 : ℝ) ≤ (N : ℝ) - i := by
    have : (i : ℝ) < N := by exact_mod_cast hiN
    linarith
  rw [xi_eq_ratio hf.ne']
  have hr : 0 ≤ fitB N c d w i / fitA N a b w i := (div_pos hg hf).le
  exact div_le_div_of_nonneg_left hi.le (by nlinarith) (by nlinarith)

-- For `N ≥ 2`, `a, b > 0`, `0 ≤ w ≤ 1`, an interior state `1 ≤ i ≤ N - 1` and `α > 0`, a fitness
-- ratio `α ≤ g_N(i) / f_N(i)` bounds the success probability from above by that of the
-- Wright–Fisher chain with constant fitness ratio `α`.
theorem xi_le_of_le_ratio (hN : 2 ≤ N) (ha : 0 < a) (hb : 0 < b) (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    {i : ℕ} (hi0 : 0 < i) (hiN : i < N) {α : ℝ} (hα : 0 < α)
    (hαr : α ≤ fitB N c d w i / fitA N a b w i) :
    xi N a b c d w i ≤ (i : ℝ) / (i + ((N : ℝ) - i) * α) := by
  have hf := fitA_pos hN ha hb hw0 hw1 hi0 hiN.le
  have hi : (0 : ℝ) < i := by exact_mod_cast hi0
  have hNi : (0 : ℝ) ≤ (N : ℝ) - i := by
    have : (i : ℝ) < N := by exact_mod_cast hiN
    linarith
  rw [xi_eq_ratio hf.ne']
  exact div_le_div_of_nonneg_left hi.le (by nlinarith) (by nlinarith)

/-! ### Monotonicity of the success probabilities -/

-- For `N ≥ 2`, `f_N` and `g_N` are affine in the number of `A` individuals.
private theorem fitA_affine (hN : 2 ≤ N) (k : ℕ) :
    ((N : ℝ) - k) * fitA N a b w (k + 1) - ((N : ℝ) - k - 1) * fitA N a b w k =
      fitA N a b w N := by
  have hM : (N : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  simp only [fitA]
  push_cast
  field_simp
  ring

private theorem fitB_affine (hN : 2 ≤ N) (k : ℕ) :
    (k : ℝ) * fitB N c d w (k + 1) = ((k : ℝ) + 1) * fitB N c d w k - fitB N c d w 0 := by
  have hM : (N : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  simp only [fitB]
  push_cast
  field_simp
  ring

-- For `N ≥ 2`, positive payoffs and `0 ≤ w ≤ 1`, the denominator of `ξ_N(i)` is positive at every
-- state `0 ≤ i ≤ N`.
theorem xi_den_pos (hN : 2 ≤ N) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hw0 : 0 ≤ w) (hw1 : w ≤ 1) {i : ℕ} (hiN : i ≤ N) :
    0 < (i : ℝ) * fitA N a b w i + ((N : ℝ) - i) * fitB N c d w i := by
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · have := fitB_pos hN hc hd hw0 hw1 (i := 0) (by omega)
    have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    simp only [Nat.cast_zero, zero_mul, zero_add, sub_zero]
    positivity
  rcases eq_or_lt_of_le hiN with rfl | hiN'
  · have := fitA_pos hN ha hb hw0 hw1 hi0 le_rfl
    have hN0 : (0 : ℝ) < i := by exact_mod_cast hi0
    simp only [sub_self, zero_mul, add_zero]
    positivity
  · have hf := fitA_pos hN ha hb hw0 hw1 hi0 hiN
    have hg := fitB_pos hN hc hd hw0 hw1 hiN'
    have hi : (0 : ℝ) < i := by exact_mod_cast hi0
    have hNi : (0 : ℝ) < (N : ℝ) - i := by
      have : (i : ℝ) < N := by exact_mod_cast hiN'
      linarith
    positivity

-- For `N ≥ 2`, positive payoffs and `0 ≤ w ≤ 1`, the success probability increases strictly
-- from each state `k < N` to `k + 1`.
theorem xi_lt_xi_succ (hN : 2 ≤ N) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hw0 : 0 ≤ w) (hw1 : w ≤ 1) {k : ℕ} (hk : k < N) :
    xi N a b c d w k < xi N a b c d w (k + 1) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · rw [xi_zero]
    exact (xi_mem_Ioo hN ha hb hc hd hw0 hw1 (i := 0 + 1) (by omega) (by omega)).1
  have hD1 := xi_den_pos hN ha hb hc hd hw0 hw1 (a := a) (b := b) (c := c) (d := d) hk.le
  have hD2 := xi_den_pos hN ha hb hc hd hw0 hw1 (a := a) (b := b) (c := c) (d := d)
    (i := k + 1) hk
  have hfk := fitA_pos hN ha hb hw0 hw1 (a := a) (b := b) hk0 hk.le
  have hfk1 := fitA_pos hN ha hb hw0 hw1 (a := a) (b := b) (i := k + 1) (by omega) hk
  have hfN := fitA_pos hN ha hb hw0 hw1 (a := a) (b := b) (i := N) (by omega) le_rfl
  have hgk := fitB_pos hN hc hd hw0 hw1 (c := c) (d := d) hk
  have hg0 := fitB_pos hN hc hd hw0 hw1 (c := c) (d := d) (i := 0) (by omega)
  have hA := fitA_affine (a := a) (b := b) (w := w) hN k
  have hB := fitB_affine (c := c) (d := d) (w := w) hN k
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk0
  have hNk : (0 : ℝ) ≤ (N : ℝ) - k - 1 := by
    have : (k : ℝ) + 1 ≤ N := by exact_mod_cast hk
    linarith
  unfold xi
  push_cast at hD2 hfk1 ⊢
  rw [div_lt_div_iff₀ hD1 hD2]
  -- the cross-multiplied difference is `f_N(N) (k + 1) g_N(k) + (N - k - 1) f_N(k) g_N(0) > 0`
  have key : ((k : ℝ) + 1) * ((N : ℝ) - k) * fitA N a b w (k + 1) * fitB N c d w k -
      (k : ℝ) * ((N : ℝ) - (k + 1)) * fitA N a b w k * fitB N c d w (k + 1) =
      fitA N a b w N * (((k : ℝ) + 1) * fitB N c d w k) +
        ((N : ℝ) - k - 1) * fitA N a b w k * fitB N c d w 0 := by
    have e1 : ((N : ℝ) - k) * fitA N a b w (k + 1) =
        ((N : ℝ) - k - 1) * fitA N a b w k + fitA N a b w N := by linarith
    calc ((k : ℝ) + 1) * ((N : ℝ) - k) * fitA N a b w (k + 1) * fitB N c d w k -
          (k : ℝ) * ((N : ℝ) - (k + 1)) * fitA N a b w k * fitB N c d w (k + 1)
        = (((N : ℝ) - k) * fitA N a b w (k + 1)) * (((k : ℝ) + 1) * fitB N c d w k) -
          (((N : ℝ) - k - 1) * fitA N a b w k) * ((k : ℝ) * fitB N c d w (k + 1)) := by ring
      _ = (((N : ℝ) - k - 1) * fitA N a b w k + fitA N a b w N) *
            (((k : ℝ) + 1) * fitB N c d w k) -
          (((N : ℝ) - k - 1) * fitA N a b w k) *
            (((k : ℝ) + 1) * fitB N c d w k - fitB N c d w 0) := by rw [e1, hB]
      _ = _ := by ring
  have hpos : 0 < fitA N a b w N * (((k : ℝ) + 1) * fitB N c d w k) +
      ((N : ℝ) - k - 1) * fitA N a b w k * fitB N c d w 0 := by positivity
  nlinarith [key, hpos]

-- For `N ≥ 2`, positive payoffs and `0 ≤ w ≤ 1`, the success probabilities form a strictly
-- increasing function of the state.
theorem strictMono_xi (hN : 2 ≤ N) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hw0 : 0 ≤ w) (hw1 : w ≤ 1) : StrictMono fun j : Fin (N + 1) => xi N a b c d w j := by
  refine Fin.strictMono_iff_lt_succ.mpr fun k => ?_
  simp only [Fin.val_castSucc, Fin.val_succ]
  exact xi_lt_xi_succ hN ha hb hc hd hw0 hw1 k.2

/-! ### The sandwich and monotonicity in the initial state -/

-- For `N ≥ 2`, positive payoffs, `0 ≤ w ≤ 1` and `0 < α ≤ γ < 1` with fitness ratios in `[α, γ]`
-- at the interior states, the fixation probability lies between the two Moran-type bounds.
theorem fixationProb_mem_bounds (hN : 2 ≤ N) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) {α γ : ℝ} (hα : 0 < α) (hαγ : α ≤ γ) (hγ : γ < 1)
    (hratio : ∀ i, 1 ≤ i → i < N →
      α ≤ fitB N c d w i / fitA N a b w i ∧ fitB N c d w i / fitA N a b w i ≤ γ)
    (i : Fin (N + 1)) :
    (1 - exp (-2 * (1 - γ)) ^ (i : ℕ)) / (1 - exp (-2 * (1 - γ)) ^ N) ≤
        fixationProb N a b c d w i ∧
      fixationProb N a b c d w i ≤
        (1 - exp (-2 * (1 - α) / α) ^ (i : ℕ)) / (1 - exp (-2 * (1 - α) / α) ^ N) := by
  have habs := isAbsorbing hN ha hb hc hd hw0 hw1 (a := a) (b := b) (c := c) (d := d)
  exact ⟨BinomialChain.one_sub_pow_div_le_fixationProb habs (hα.trans_le hαγ) hγ
      (fun j hj0 hjN => le_xi_of_ratio_le hN ha hb hc hd hw0 hw1 hj0 hjN (hratio j hj0 hjN).2) i,
    BinomialChain.fixationProb_le_one_sub_pow_div habs hα (hαγ.trans_lt hγ)
      (fun j hj0 hjN => xi_le_of_le_ratio hN ha hb hw0 hw1 hj0 hjN hα (hratio j hj0 hjN).1) i⟩

-- For `N ≥ 2`, positive payoffs and `0 ≤ w ≤ 1`, the fixation probability increases strictly with
-- the initial number of `A` individuals.
theorem strictMono_fixationProb (hN : 2 ≤ N) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) : StrictMono (fixationProb N a b c d w) :=
  BinomialChain.strictMono_fixationProb (isAbsorbing hN ha hb hc hd hw0 hw1)
    (strictMono_xi hN ha hb hc hd hw0 hw1)

/-! ### Partial derivatives in the payoffs and the selection parameter -/

-- The fitnesses are affine in each payoff and in the selection parameter.
private theorem hasDerivAt_fitA_a (N : ℕ) (b w : ℝ) (i : ℕ) (a : ℝ) :
    HasDerivAt (fun x => fitA N x b w i) (w * (((i : ℝ) - 1) / ((N : ℝ) - 1))) a := by
  have h : (fun x => fitA N x b w i) = fun x => (w * (((i : ℝ) - 1) / ((N : ℝ) - 1))) * x +
      (1 - w + w * (b * ((N : ℝ) - i) / ((N : ℝ) - 1))) := by
    funext x
    simp only [fitA]
    ring
  rw [h]
  simpa using ((hasDerivAt_id' a).const_mul (w * (((i : ℝ) - 1) / ((N : ℝ) - 1)))).add_const
    (1 - w + w * (b * ((N : ℝ) - i) / ((N : ℝ) - 1)))

private theorem hasDerivAt_fitA_b (N : ℕ) (a w : ℝ) (i : ℕ) (b : ℝ) :
    HasDerivAt (fun x => fitA N a x w i) (w * (((N : ℝ) - i) / ((N : ℝ) - 1))) b := by
  have h : (fun x => fitA N a x w i) = fun x => (w * (((N : ℝ) - i) / ((N : ℝ) - 1))) * x +
      (1 - w + w * (a * ((i : ℝ) - 1) / ((N : ℝ) - 1))) := by
    funext x
    simp only [fitA]
    ring
  rw [h]
  simpa using ((hasDerivAt_id' b).const_mul (w * (((N : ℝ) - i) / ((N : ℝ) - 1)))).add_const
    (1 - w + w * (a * ((i : ℝ) - 1) / ((N : ℝ) - 1)))

private theorem hasDerivAt_fitA_w (N : ℕ) (a b : ℝ) (i : ℕ) (w : ℝ) :
    HasDerivAt (fun x => fitA N a b x i)
      ((a * ((i : ℝ) - 1) + b * ((N : ℝ) - i)) / ((N : ℝ) - 1) - 1) w := by
  have h : (fun x => fitA N a b x i) = fun x =>
      ((a * ((i : ℝ) - 1) + b * ((N : ℝ) - i)) / ((N : ℝ) - 1) - 1) * x + 1 := by
    funext x
    simp only [fitA]
    ring
  rw [h]
  simpa using ((hasDerivAt_id' w).const_mul
    ((a * ((i : ℝ) - 1) + b * ((N : ℝ) - i)) / ((N : ℝ) - 1) - 1)).add_const 1

private theorem hasDerivAt_fitB_c (N : ℕ) (d w : ℝ) (i : ℕ) (c : ℝ) :
    HasDerivAt (fun x => fitB N x d w i) (w * ((i : ℝ) / ((N : ℝ) - 1))) c := by
  have h : (fun x => fitB N x d w i) = fun x => (w * ((i : ℝ) / ((N : ℝ) - 1))) * x +
      (1 - w + w * (d * ((N : ℝ) - i - 1) / ((N : ℝ) - 1))) := by
    funext x
    simp only [fitB]
    ring
  rw [h]
  simpa using ((hasDerivAt_id' c).const_mul (w * ((i : ℝ) / ((N : ℝ) - 1)))).add_const
    (1 - w + w * (d * ((N : ℝ) - i - 1) / ((N : ℝ) - 1)))

private theorem hasDerivAt_fitB_d (N : ℕ) (c w : ℝ) (i : ℕ) (d : ℝ) :
    HasDerivAt (fun x => fitB N c x w i) (w * (((N : ℝ) - i - 1) / ((N : ℝ) - 1))) d := by
  have h : (fun x => fitB N c x w i) = fun x => (w * (((N : ℝ) - i - 1) / ((N : ℝ) - 1))) * x +
      (1 - w + w * (c * (i : ℝ) / ((N : ℝ) - 1))) := by
    funext x
    simp only [fitB]
    ring
  rw [h]
  simpa using ((hasDerivAt_id' d).const_mul (w * (((N : ℝ) - i - 1) / ((N : ℝ) - 1)))).add_const
    (1 - w + w * (c * (i : ℝ) / ((N : ℝ) - 1)))

private theorem hasDerivAt_fitB_w (N : ℕ) (c d : ℝ) (i : ℕ) (w : ℝ) :
    HasDerivAt (fun x => fitB N c d x i)
      ((c * (i : ℝ) + d * ((N : ℝ) - i - 1)) / ((N : ℝ) - 1) - 1) w := by
  have h : (fun x => fitB N c d x i) = fun x =>
      ((c * (i : ℝ) + d * ((N : ℝ) - i - 1)) / ((N : ℝ) - 1) - 1) * x + 1 := by
    funext x
    simp only [fitB]
    ring
  rw [h]
  simpa using ((hasDerivAt_id' w).const_mul
    ((c * (i : ℝ) + d * ((N : ℝ) - i - 1)) / ((N : ℝ) - 1) - 1)).add_const 1

-- The quotient rule for `ξ = i F / (i F + (N - i) G)` along a parameter.
private theorem hasDerivAt_xi_of {F G : ℝ → ℝ} {F' G' t₀ : ℝ} (N i : ℕ)
    (hF : HasDerivAt F F' t₀) (hG : HasDerivAt G G' t₀)
    (hden : (i : ℝ) * F t₀ + ((N : ℝ) - i) * G t₀ ≠ 0) :
    HasDerivAt (fun t => (i : ℝ) * F t / ((i : ℝ) * F t + ((N : ℝ) - i) * G t))
      ((i : ℝ) * ((N : ℝ) - i) * (F' * G t₀ - F t₀ * G') /
        ((i : ℝ) * F t₀ + ((N : ℝ) - i) * G t₀) ^ 2) t₀ := by
  have h := (hF.const_mul (i : ℝ)).fun_div ((hF.const_mul (i : ℝ)).fun_add
    (hG.const_mul ((N : ℝ) - i))) hden
  convert h using 1
  field_simp
  ring

-- At an interior state `0 < i < N` and for `den > 0`, the derivative of `ξ_N(i)` has the sign of
-- `F' g - f G'`.
private theorem xi_deriv_pos_iff {N i : ℕ} (hi0 : 0 < i) (hiN : i < N) {F' G' f g den : ℝ}
    (hden : 0 < den) :
    (0 < (i : ℝ) * ((N : ℝ) - i) * (F' * g - f * G') / den ^ 2 ↔ 0 < F' * g - f * G') ∧
    (0 ≤ (i : ℝ) * ((N : ℝ) - i) * (F' * g - f * G') / den ^ 2 ↔ 0 ≤ F' * g - f * G') := by
  have hi : (0 : ℝ) < i := by exact_mod_cast hi0
  have hNi : (0 : ℝ) < (N : ℝ) - i := by
    have : (i : ℝ) < N := by exact_mod_cast hiN
    linarith
  have hk : 0 < (i : ℝ) * ((N : ℝ) - i) / den ^ 2 := by positivity
  have he : (i : ℝ) * ((N : ℝ) - i) * (F' * g - f * G') / den ^ 2 =
      (i : ℝ) * ((N : ℝ) - i) / den ^ 2 * (F' * g - f * G') := by ring
  rw [he]
  exact ⟨mul_pos_iff_of_pos_left hk, mul_nonneg_iff_of_pos_left hk⟩

-- At an interior state `0 < i < N` and for `den > 0`, the derivative of `ξ_N(i)` is a positive
-- multiple of `F' g - f G'`.
private theorem xi_deriv_factor {N i : ℕ} (hi0 : 0 < i) (hiN : i < N) (X : ℝ) {den : ℝ}
    (hden : 0 < den) :
    0 < (i : ℝ) * ((N : ℝ) - i) / den ^ 2 ∧
      (i : ℝ) * ((N : ℝ) - i) * X / den ^ 2 = (i : ℝ) * ((N : ℝ) - i) / den ^ 2 * X := by
  have hi : (0 : ℝ) < i := by exact_mod_cast hi0
  have hNi : (0 : ℝ) < (N : ℝ) - i := by
    have : (i : ℝ) < N := by exact_mod_cast hiN
    linarith
  exact ⟨by positivity, by ring⟩

-- For `N ≥ 2`, positive payoffs, `0 < w ≤ 1` and an interior state, the partial derivative in `a`
-- exists, and it is positive when `N ≥ 3`.
theorem exists_hasDerivAt_fixationProb_a (hN : 2 ≤ N) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) (hw0 : 0 < w) (hw1 : w ≤ 1) {i : Fin (N + 1)} (hi0 : 0 < (i : ℕ))
    (hiN : (i : ℕ) < N) :
    ∃ D, HasDerivAt (fun x => fixationProb N x b c d w i) D a ∧ (3 ≤ N → 0 < D) := by
  have hev : ∀ᶠ x in 𝓝 a, BinomialChain.IsAbsorbing N fun j => xi N x b c d w j :=
    (eventually_gt_nhds ha).mono fun x hx => isAbsorbing hN hx hb hc hd hw0.le hw1
  have hξ' : ∀ j : Fin (N + 1), HasDerivAt (fun x => xi N x b c d w j)
      ((j : ℝ) * ((N : ℝ) - j) * (w * (((j : ℝ) - 1) / ((N : ℝ) - 1)) * fitB N c d w j -
        fitA N a b w j * 0) / ((j : ℝ) * fitA N a b w j + ((N : ℝ) - j) * fitB N c d w j) ^ 2)
        a := fun j =>
    hasDerivAt_xi_of N j (hasDerivAt_fitA_a N b w j a) (hasDerivAt_const a _)
      (xi_den_pos hN ha hb hc hd hw0.le hw1 (Nat.lt_succ_iff.mp j.2)).ne'
  by_cases h3 : 3 ≤ N
  · have hM : (0 : ℝ) < (N : ℝ) - 1 := by
      have : (2 : ℝ) ≤ N := by exact_mod_cast hN
      linarith
    have hnonneg : ∀ k : Fin (N + 1), 0 < (k : ℕ) → (k : ℕ) < N →
        0 ≤ (k : ℝ) * ((N : ℝ) - k) * (w * (((k : ℝ) - 1) / ((N : ℝ) - 1)) * fitB N c d w k -
          fitA N a b w k * 0) /
          ((k : ℝ) * fitA N a b w k + ((N : ℝ) - k) * fitB N c d w k) ^ 2 := by
      intro k hk0 hkN
      have hg := fitB_pos hN hc hd hw0.le hw1 hkN
      have hk1 : (0 : ℝ) ≤ (k : ℝ) - 1 := by
        have : (1 : ℝ) ≤ k := by exact_mod_cast hk0
        linarith
      refine ((xi_deriv_pos_iff hk0 hkN
        (xi_den_pos hN ha hb hc hd hw0.le hw1 hkN.le)).2).mpr ?_
      rw [mul_zero, sub_zero]
      positivity
    have hk₀ : 0 < ((2 : ℕ) : ℝ) * ((N : ℝ) - (2 : ℕ)) *
        (w * ((((2 : ℕ) : ℝ) - 1) / ((N : ℝ) - 1)) * fitB N c d w 2 - fitA N a b w 2 * 0) /
        (((2 : ℕ) : ℝ) * fitA N a b w 2 + ((N : ℝ) - (2 : ℕ)) * fitB N c d w 2) ^ 2 := by
      have hg := fitB_pos hN hc hd hw0.le hw1 (i := 2) (by omega)
      refine ((xi_deriv_pos_iff (i := 2) (by omega) (by omega)
        (xi_den_pos hN ha hb hc hd hw0.le hw1 (i := 2) (by omega))).1).mpr ?_
      rw [mul_zero, sub_zero]
      norm_num
      positivity
    obtain ⟨D, hD, hpos⟩ := BinomialChain.exists_hasDerivAt_fixationProb_pos hev hξ'
      (strictMono_xi hN ha hb hc hd hw0.le hw1).monotone hnonneg
      (k₀ := ⟨2, by omega⟩) (by simp) (by simp; omega) hk₀ hi0 hiN
    exact ⟨D, hD, fun _ => hpos⟩
  · obtain ⟨D, hD⟩ := BinomialChain.exists_hasDerivAt_fixationProb hev hξ' i
    exact ⟨D, hD, fun h => absurd h h3⟩

-- For `N ≥ 2`, positive payoffs, `0 < w ≤ 1` and an interior state, the partial derivative in `b`
-- exists and is positive.
theorem exists_hasDerivAt_fixationProb_b (hN : 2 ≤ N) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) (hw0 : 0 < w) (hw1 : w ≤ 1) {i : Fin (N + 1)} (hi0 : 0 < (i : ℕ))
    (hiN : (i : ℕ) < N) :
    ∃ D, HasDerivAt (fun x => fixationProb N a x c d w i) D b ∧ 0 < D := by
  have hev : ∀ᶠ x in 𝓝 b, BinomialChain.IsAbsorbing N fun j => xi N a x c d w j :=
    (eventually_gt_nhds hb).mono fun x hx => isAbsorbing hN ha hx hc hd hw0.le hw1
  have hξ' : ∀ j : Fin (N + 1), HasDerivAt (fun x => xi N a x c d w j)
      ((j : ℝ) * ((N : ℝ) - j) * (w * (((N : ℝ) - j) / ((N : ℝ) - 1)) * fitB N c d w j -
        fitA N a b w j * 0) / ((j : ℝ) * fitA N a b w j + ((N : ℝ) - j) * fitB N c d w j) ^ 2)
        b := fun j =>
    hasDerivAt_xi_of N j (hasDerivAt_fitA_b N a w j b) (hasDerivAt_const b _)
      (xi_den_pos hN ha hb hc hd hw0.le hw1 (Nat.lt_succ_iff.mp j.2)).ne'
  have hM : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hpos : ∀ k : Fin (N + 1), 0 < (k : ℕ) → (k : ℕ) < N →
      0 < (k : ℝ) * ((N : ℝ) - k) * (w * (((N : ℝ) - k) / ((N : ℝ) - 1)) * fitB N c d w k -
        fitA N a b w k * 0) /
        ((k : ℝ) * fitA N a b w k + ((N : ℝ) - k) * fitB N c d w k) ^ 2 := by
    intro k hk0 hkN
    obtain ⟨hK, he⟩ := xi_deriv_factor hk0 hkN (w * (((N : ℝ) - k) / ((N : ℝ) - 1)) *
      fitB N c d w k - fitA N a b w k * 0) (xi_den_pos hN ha hb hc hd hw0.le hw1 hkN.le)
    rw [he]
    have hg := fitB_pos hN hc hd hw0.le hw1 hkN
    have hNk : (0 : ℝ) < (N : ℝ) - k := by
      have : (k : ℝ) < N := by exact_mod_cast hkN
      linarith
    refine mul_pos hK ?_
    rw [mul_zero, sub_zero]
    positivity
  have h1N : (1 : ℕ) < N := by omega
  exact BinomialChain.exists_hasDerivAt_fixationProb_pos hev hξ'
    (strictMono_xi hN ha hb hc hd hw0.le hw1).monotone (fun k hk0 hkN => (hpos k hk0 hkN).le)
    (k₀ := ⟨1, by omega⟩) (by simp) (by simpa using h1N) (hpos _ (by simp) (by simpa using h1N))
    hi0 hiN

-- For `N ≥ 2`, positive payoffs, `0 < w ≤ 1` and an interior state, the partial derivative in `c`
-- exists and is negative.
theorem exists_hasDerivAt_fixationProb_c (hN : 2 ≤ N) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) (hw0 : 0 < w) (hw1 : w ≤ 1) {i : Fin (N + 1)} (hi0 : 0 < (i : ℕ))
    (hiN : (i : ℕ) < N) :
    ∃ D, HasDerivAt (fun x => fixationProb N a b x d w i) D c ∧ D < 0 := by
  have hev : ∀ᶠ x in 𝓝 c, BinomialChain.IsAbsorbing N fun j => xi N a b x d w j :=
    (eventually_gt_nhds hc).mono fun x hx => isAbsorbing hN ha hb hx hd hw0.le hw1
  have hξ' : ∀ j : Fin (N + 1), HasDerivAt (fun x => xi N a b x d w j)
      ((j : ℝ) * ((N : ℝ) - j) * (0 * fitB N c d w j -
        fitA N a b w j * (w * ((j : ℝ) / ((N : ℝ) - 1)))) /
        ((j : ℝ) * fitA N a b w j + ((N : ℝ) - j) * fitB N c d w j) ^ 2) c := fun j =>
    hasDerivAt_xi_of N j (hasDerivAt_const c _) (hasDerivAt_fitB_c N d w j c)
      (xi_den_pos hN ha hb hc hd hw0.le hw1 (Nat.lt_succ_iff.mp j.2)).ne'
  have hM : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hneg : ∀ k : Fin (N + 1), 0 < (k : ℕ) → (k : ℕ) < N →
      (k : ℝ) * ((N : ℝ) - k) * (0 * fitB N c d w k -
        fitA N a b w k * (w * ((k : ℝ) / ((N : ℝ) - 1)))) /
        ((k : ℝ) * fitA N a b w k + ((N : ℝ) - k) * fitB N c d w k) ^ 2 < 0 := by
    intro k hk0 hkN
    obtain ⟨hK, he⟩ := xi_deriv_factor hk0 hkN (0 * fitB N c d w k -
      fitA N a b w k * (w * ((k : ℝ) / ((N : ℝ) - 1))))
      (xi_den_pos hN ha hb hc hd hw0.le hw1 hkN.le)
    rw [he]
    have hf := fitA_pos hN ha hb hw0.le hw1 hk0 hkN.le
    have hk : (0 : ℝ) < k := by exact_mod_cast hk0
    refine mul_neg_of_pos_of_neg hK ?_
    have : 0 < fitA N a b w k * (w * ((k : ℝ) / ((N : ℝ) - 1))) := by positivity
    linarith
  have h1N : (1 : ℕ) < N := by omega
  exact BinomialChain.exists_hasDerivAt_fixationProb_neg hev hξ'
    (strictMono_xi hN ha hb hc hd hw0.le hw1).monotone (fun k hk0 hkN => (hneg k hk0 hkN).le)
    (k₀ := ⟨1, by omega⟩) (by simp) (by simpa using h1N) (hneg _ (by simp) (by simpa using h1N))
    hi0 hiN

-- For `N ≥ 2`, positive payoffs, `0 < w ≤ 1` and an interior state, the partial derivative in `d`
-- exists, and it is negative when `N ≥ 3`.
theorem exists_hasDerivAt_fixationProb_d (hN : 2 ≤ N) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) (hw0 : 0 < w) (hw1 : w ≤ 1) {i : Fin (N + 1)} (hi0 : 0 < (i : ℕ))
    (hiN : (i : ℕ) < N) :
    ∃ D, HasDerivAt (fun x => fixationProb N a b c x w i) D d ∧ (3 ≤ N → D < 0) := by
  have hev : ∀ᶠ x in 𝓝 d, BinomialChain.IsAbsorbing N fun j => xi N a b c x w j :=
    (eventually_gt_nhds hd).mono fun x hx => isAbsorbing hN ha hb hc hx hw0.le hw1
  have hξ' : ∀ j : Fin (N + 1), HasDerivAt (fun x => xi N a b c x w j)
      ((j : ℝ) * ((N : ℝ) - j) * (0 * fitB N c d w j -
        fitA N a b w j * (w * (((N : ℝ) - j - 1) / ((N : ℝ) - 1)))) /
        ((j : ℝ) * fitA N a b w j + ((N : ℝ) - j) * fitB N c d w j) ^ 2) d := fun j =>
    hasDerivAt_xi_of N j (hasDerivAt_const d _) (hasDerivAt_fitB_d N c w j d)
      (xi_den_pos hN ha hb hc hd hw0.le hw1 (Nat.lt_succ_iff.mp j.2)).ne'
  by_cases h3 : 3 ≤ N
  · have hM : (0 : ℝ) < (N : ℝ) - 1 := by
      have : (2 : ℝ) ≤ N := by exact_mod_cast hN
      linarith
    have hnonpos : ∀ k : Fin (N + 1), 0 < (k : ℕ) → (k : ℕ) < N →
        (k : ℝ) * ((N : ℝ) - k) * (0 * fitB N c d w k -
          fitA N a b w k * (w * (((N : ℝ) - k - 1) / ((N : ℝ) - 1)))) /
          ((k : ℝ) * fitA N a b w k + ((N : ℝ) - k) * fitB N c d w k) ^ 2 ≤ 0 := by
      intro k hk0 hkN
      obtain ⟨hK, he⟩ := xi_deriv_factor hk0 hkN (0 * fitB N c d w k -
        fitA N a b w k * (w * (((N : ℝ) - k - 1) / ((N : ℝ) - 1))))
        (xi_den_pos hN ha hb hc hd hw0.le hw1 hkN.le)
      rw [he]
      have hf := fitA_pos hN ha hb hw0.le hw1 hk0 hkN.le
      have hNk : (0 : ℝ) ≤ (N : ℝ) - k - 1 := by
        have : (k : ℝ) + 1 ≤ N := by exact_mod_cast hkN
        linarith
      refine mul_nonpos_of_nonneg_of_nonpos hK.le ?_
      have : 0 ≤ fitA N a b w k * (w * (((N : ℝ) - k - 1) / ((N : ℝ) - 1))) := by positivity
      linarith
    have hk₀ : ((1 : ℕ) : ℝ) * ((N : ℝ) - (1 : ℕ)) * (0 * fitB N c d w 1 -
        fitA N a b w 1 * (w * (((N : ℝ) - (1 : ℕ) - 1) / ((N : ℝ) - 1)))) /
        (((1 : ℕ) : ℝ) * fitA N a b w 1 + ((N : ℝ) - (1 : ℕ)) * fitB N c d w 1) ^ 2 < 0 := by
      obtain ⟨hK, he⟩ := xi_deriv_factor (i := 1) (N := N) (by omega) (by omega)
        (0 * fitB N c d w 1 - fitA N a b w 1 * (w * (((N : ℝ) - (1 : ℕ) - 1) / ((N : ℝ) - 1))))
        (xi_den_pos hN ha hb hc hd hw0.le hw1 (i := 1) (by omega))
      rw [he]
      have hf := fitA_pos hN ha hb hw0.le hw1 (a := a) (b := b) (i := 1) le_rfl (by omega)
      have hN3 : (0 : ℝ) < (N : ℝ) - (1 : ℕ) - 1 := by
        have : (3 : ℝ) ≤ N := by exact_mod_cast h3
        push_cast
        linarith
      refine mul_neg_of_pos_of_neg hK ?_
      have : 0 < fitA N a b w 1 * (w * (((N : ℝ) - (1 : ℕ) - 1) / ((N : ℝ) - 1))) := by
        positivity
      linarith
    obtain ⟨D, hD, hneg⟩ := BinomialChain.exists_hasDerivAt_fixationProb_neg hev hξ'
      (strictMono_xi hN ha hb hc hd hw0.le hw1).monotone hnonpos
      (k₀ := ⟨1, by omega⟩) (by simp) (by simp; omega) hk₀ hi0 hiN
    exact ⟨D, hD, fun _ => hneg⟩
  · obtain ⟨D, hD⟩ := BinomialChain.exists_hasDerivAt_fixationProb hev hξ' i
    exact ⟨D, hD, fun h => absurd h h3⟩

-- For `N ≥ 2`, positive payoffs, `0 < w < 1` and an interior state, the partial derivative in `w`
-- exists, and it is positive when `g_N < f_N` at every interior state.
theorem exists_hasDerivAt_fixationProb_w (hN : 2 ≤ N) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) (hw0 : 0 < w) (hw1 : w < 1) {i : Fin (N + 1)} (hi0 : 0 < (i : ℕ))
    (hiN : (i : ℕ) < N) :
    ∃ D, HasDerivAt (fun x => fixationProb N a b c d x i) D w ∧
      ((∀ j, 1 ≤ j → j < N → fitB N c d w j < fitA N a b w j) → 0 < D) := by
  have hev : ∀ᶠ x in 𝓝 w, BinomialChain.IsAbsorbing N fun j => xi N a b c d x j := by
    filter_upwards [Ioo_mem_nhds hw0 hw1] with x hx
    exact isAbsorbing hN ha hb hc hd hx.1.le hx.2.le
  have hξ' : ∀ j : Fin (N + 1), HasDerivAt (fun x => xi N a b c d x j)
      ((j : ℝ) * ((N : ℝ) - j) *
        (((a * ((j : ℝ) - 1) + b * ((N : ℝ) - j)) / ((N : ℝ) - 1) - 1) * fitB N c d w j -
          fitA N a b w j * ((c * (j : ℝ) + d * ((N : ℝ) - j - 1)) / ((N : ℝ) - 1) - 1)) /
        ((j : ℝ) * fitA N a b w j + ((N : ℝ) - j) * fitB N c d w j) ^ 2) w := fun j =>
    hasDerivAt_xi_of N j (hasDerivAt_fitA_w N a b j w) (hasDerivAt_fitB_w N c d j w)
      (xi_den_pos hN ha hb hc hd hw0.le hw1.le (Nat.lt_succ_iff.mp j.2)).ne'
  by_cases hdom : ∀ j, 1 ≤ j → j < N → fitB N c d w j < fitA N a b w j
  · -- `F' g - f G'` is the difference of the expected payoffs, `(f - g) / w`
    have hpos : ∀ k : Fin (N + 1), 0 < (k : ℕ) → (k : ℕ) < N →
        0 < (k : ℝ) * ((N : ℝ) - k) *
          (((a * ((k : ℝ) - 1) + b * ((N : ℝ) - k)) / ((N : ℝ) - 1) - 1) * fitB N c d w k -
            fitA N a b w k * ((c * (k : ℝ) + d * ((N : ℝ) - k - 1)) / ((N : ℝ) - 1) - 1)) /
          ((k : ℝ) * fitA N a b w k + ((N : ℝ) - k) * fitB N c d w k) ^ 2 := by
      intro k hk0 hkN
      obtain ⟨hK, he⟩ := xi_deriv_factor hk0 hkN
        (((a * ((k : ℝ) - 1) + b * ((N : ℝ) - k)) / ((N : ℝ) - 1) - 1) * fitB N c d w k -
          fitA N a b w k * ((c * (k : ℝ) + d * ((N : ℝ) - k - 1)) / ((N : ℝ) - 1) - 1))
        (xi_den_pos hN ha hb hc hd hw0.le hw1.le hkN.le)
      rw [he]
      refine mul_pos hK ?_
      have hfg := hdom k hk0 hkN
      have hdiff : fitA N a b w k - fitB N c d w k =
          w * ((a * ((k : ℝ) - 1) + b * ((N : ℝ) - k)) / ((N : ℝ) - 1) -
            (c * (k : ℝ) + d * ((N : ℝ) - k - 1)) / ((N : ℝ) - 1)) := by
        simp only [fitA, fitB]
        ring
      have hX : ((a * ((k : ℝ) - 1) + b * ((N : ℝ) - k)) / ((N : ℝ) - 1) - 1) *
            fitB N c d w k -
          fitA N a b w k * ((c * (k : ℝ) + d * ((N : ℝ) - k - 1)) / ((N : ℝ) - 1) - 1) =
          (a * ((k : ℝ) - 1) + b * ((N : ℝ) - k)) / ((N : ℝ) - 1) -
            (c * (k : ℝ) + d * ((N : ℝ) - k - 1)) / ((N : ℝ) - 1) := by
        simp only [fitA, fitB]
        ring
      rw [hX]
      by_contra hcon
      push Not at hcon
      have : w * ((a * ((k : ℝ) - 1) + b * ((N : ℝ) - k)) / ((N : ℝ) - 1) -
          (c * (k : ℝ) + d * ((N : ℝ) - k - 1)) / ((N : ℝ) - 1)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hw0.le hcon
      linarith
    have h1N : (1 : ℕ) < N := by omega
    obtain ⟨D, hD, hDpos⟩ := BinomialChain.exists_hasDerivAt_fixationProb_pos hev hξ'
      (strictMono_xi hN ha hb hc hd hw0.le hw1.le).monotone
      (fun k hk0 hkN => (hpos k hk0 hkN).le) (k₀ := ⟨1, by omega⟩) (by simp)
      (by simpa using h1N) (hpos _ (by simp) (by simpa using h1N)) hi0 hiN
    exact ⟨D, hD, fun _ => hDpos⟩
  · obtain ⟨D, hD⟩ := BinomialChain.exists_hasDerivAt_fixationProb hev hξ' i
    exact ⟨D, hD, fun h => absurd h hdom⟩

/-! ### The standing assumption -/

-- At `w = 0` both fitnesses are `1`.
theorem fitA_zero (N : ℕ) (a b : ℝ) (i : ℕ) : fitA N a b 0 i = 1 := by simp [fitA]

theorem fitB_zero (N : ℕ) (c d : ℝ) (i : ℕ) : fitB N c d 0 i = 1 := by simp [fitB]

-- The standing assumption fails at `w = 0`.
theorem not_strongSelection_zero (a b c d : ℝ) (N₀ : ℕ) (α γ : ℝ) :
    ¬ StrongSelection a b c d 0 N₀ α γ := by
  rintro ⟨hN₀, -, -, hγ, hr⟩
  have h := (hr N₀ le_rfl 1 le_rfl (by omega)).2
  rw [fitA_zero, fitB_zero, div_one] at h
  linarith

-- For positive payoffs and `0 < w ≤ 1`, strict dominance of `A`, `a > c` and `b > d`, gives the
-- standing assumption, with
-- `N₀ = max 3 ⌈3 + 2c / m⌉`, `m = min (a - c) (b - d)`, `α = (1 - w + w min(c, d)) / F` and
-- `γ = 1 - w m / (4 F)`, `F = 1 - w + w max(a, b)`.
theorem exists_strongSelection (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hw0 : 0 < w) (hw1 : w ≤ 1) (hca : c < a) (hdb : d < b) :
    ∃ N₀ α γ, StrongSelection a b c d w N₀ α γ := by
  have hm0 : 0 < min (a - c) (b - d) := lt_min (sub_pos.mpr hca) (sub_pos.mpr hdb)
  set m := min (a - c) (b - d) with hm
  have hF : 0 < 1 - w + w * max a b := one_sub_add_mul_pos hw0.le hw1 (lt_max_of_lt_left ha)
  have hG : 0 < 1 - w + w * min c d := one_sub_add_mul_pos hw0.le hw1 (lt_min hc hd)
  set F := 1 - w + w * max a b with hFdef
  set G := 1 - w + w * min c d with hGdef
  have key : ∀ N : ℕ, max 3 ⌈3 + 2 * c / m⌉₊ ≤ N → ∀ i : ℕ, 1 ≤ i → i < N →
      G / F ≤ fitB N c d w i / fitA N a b w i ∧
        fitB N c d w i / fitA N a b w i ≤ 1 - w * m / (4 * F) := by
    intro N hN i hi1 hiN
    have hN3 : 3 ≤ N := le_trans (le_max_left _ _) hN
    have hNc : 3 + 2 * c / m ≤ (N : ℝ) := Nat.ceil_le.mp (le_trans (le_max_right _ _) hN)
    have hNr : (3 : ℝ) ≤ N := by exact_mod_cast hN3
    have hM : (0 : ℝ) < (N : ℝ) - 1 := by linarith
    have hi1r : (0 : ℝ) ≤ (i : ℝ) - 1 := by
      have : (1 : ℝ) ≤ i := by exact_mod_cast hi1
      linarith
    have hiNr : (0 : ℝ) ≤ (N : ℝ) - i - 1 := by
      have : (i : ℝ) + 1 ≤ N := by exact_mod_cast hiN
      linarith
    have hi0r : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
    have hf := fitA_pos (by omega) ha hb hw0.le hw1 hi1 hiN.le (a := a) (b := b) (N := N)
    have hg := fitB_pos (by omega) hc hd hw0.le hw1 hiN (c := c) (d := d) (N := N)
    have hfA : fitA N a b w i =
        1 - w + w * ((a * ((i : ℝ) - 1) + b * ((N : ℝ) - i)) / ((N : ℝ) - 1)) := rfl
    have hfB : fitB N c d w i =
        1 - w + w * ((c * (i : ℝ) + d * ((N : ℝ) - i - 1)) / ((N : ℝ) - 1)) := rfl
    -- the expected payoffs lie between the payoffs
    have hpA : (a * ((i : ℝ) - 1) + b * ((N : ℝ) - i)) / ((N : ℝ) - 1) ≤ max a b := by
      rw [div_le_iff₀ hM]
      nlinarith [mul_le_mul_of_nonneg_right (le_max_left a b) hi1r,
        mul_le_mul_of_nonneg_right (le_max_right a b) (by linarith : (0 : ℝ) ≤ (N : ℝ) - i)]
    have hpB : min c d ≤ (c * (i : ℝ) + d * ((N : ℝ) - i - 1)) / ((N : ℝ) - 1) := by
      rw [le_div_iff₀ hM]
      nlinarith [mul_le_mul_of_nonneg_right (min_le_left c d) hi0r,
        mul_le_mul_of_nonneg_right (min_le_right c d) hiNr]
    -- the payoff advantage of `A` is at least `m / 4`
    have hmN : 3 * m + 2 * c ≤ m * N := by
      have h := mul_le_mul_of_nonneg_left hNc hm0.le
      have he : m * (3 + 2 * c / m) = 3 * m + 2 * c := by field_simp
      linarith
    have hadv : m / 4 ≤ (a * ((i : ℝ) - 1) + b * ((N : ℝ) - i)) / ((N : ℝ) - 1) -
        (c * (i : ℝ) + d * ((N : ℝ) - i - 1)) / ((N : ℝ) - 1) := by
      rw [← sub_div, le_div_iff₀ hM]
      nlinarith [mul_le_mul_of_nonneg_right (min_le_left (a - c) (b - d)) hi1r,
        mul_le_mul_of_nonneg_right (min_le_right (a - c) (b - d)) hiNr]
    have hfle : fitA N a b w i ≤ F := by
      rw [hfA, hFdef]
      nlinarith [mul_le_mul_of_nonneg_left hpA hw0.le]
    have hgge : G ≤ fitB N c d w i := by
      rw [hfB, hGdef]
      nlinarith [mul_le_mul_of_nonneg_left hpB hw0.le]
    have hgap : w * m / 4 ≤ fitA N a b w i - fitB N c d w i := by
      rw [hfA, hfB]
      nlinarith [mul_le_mul_of_nonneg_left hadv hw0.le]
    constructor
    · rw [div_le_div_iff₀ hF hf]
      nlinarith [mul_le_mul_of_nonneg_left hfle hG.le, mul_le_mul_of_nonneg_left hgge hf.le]
    · rw [div_le_iff₀ hf]
      have h1 : w * m / (4 * F) * fitA N a b w i ≤ w * m / 4 := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        have := mul_le_mul_of_nonneg_left hfle (by positivity : (0 : ℝ) ≤ w * m)
        nlinarith
      nlinarith
  refine ⟨max 3 ⌈3 + 2 * c / m⌉₊, G / F, 1 - w * m / (4 * F),
    ⟨le_trans (by norm_num) (le_max_left _ _), div_pos hG hF, ?_, ?_, key⟩⟩
  · have h := key (max 3 ⌈3 + 2 * c / m⌉₊) le_rfl 1 le_rfl
      (lt_of_lt_of_le (by norm_num) (le_max_left _ _))
    exact h.1.trans h.2
  · have : 0 < w * m / (4 * F) := by positivity
    linarith

/-! ### Moran-type bounds and their large-population consequences -/

-- For `ρ < 1`, the bounds are fixation probabilities of the Moran process with constant fitness
-- `ρ⁻¹`.
theorem moranFixation_inv {ρ : ℝ} (hρ1 : ρ < 1) (N i : ℕ) :
    MathlibExt.Biology.PopulationGenetics.Moran.moranFixation ρ⁻¹ N i =
      (1 - ρ ^ i) / (1 - ρ ^ N) := by
  unfold MathlibExt.Biology.PopulationGenetics.Moran.moranFixation
  rw [ite_eq_right (inv_ne_one.mpr hρ1.ne), inv_inv]

-- `(1 - ρ^i) / (1 - ρ^N) ≥ 1 - ρ^i` for `0 ≤ ρ < 1` and `N ≥ 1`.
private theorem one_sub_pow_le_div {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) {N : ℕ} (hN : 1 ≤ N)
    (i : ℕ) : 1 - ρ ^ i ≤ (1 - ρ ^ i) / (1 - ρ ^ N) := by
  have hden : 0 < 1 - ρ ^ N := sub_pos.mpr (pow_lt_one₀ hρ0 hρ1 (by omega))
  have hden1 : 1 - ρ ^ N ≤ 1 := by linarith [pow_nonneg hρ0 N]
  have hnum : 0 ≤ 1 - ρ ^ i := sub_nonneg.mpr (pow_le_one₀ hρ0 hρ1.le)
  rw [le_div_iff₀ hden]
  nlinarith

-- For positive payoffs and `0 ≤ w ≤ 1`, under the standing assumption, `1 - ρ^i ≤ p_N(i)` for
-- every `N ≥ N₀` and every state `i`.
private theorem one_sub_pow_le_fixationProb (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) {N₀ : ℕ} {α γ : ℝ}
    (h : StrongSelection a b c d w N₀ α γ) {N : ℕ} (hN : N₀ ≤ N) (i : Fin (N + 1)) :
    1 - exp (-2 * (1 - γ)) ^ (i : ℕ) ≤ fixationProb N a b c d w i := by
  obtain ⟨hN₀, hα, hαγ, hγ, hr⟩ := h
  have hρ1 : exp (-2 * (1 - γ)) < 1 := exp_lt_one_iff.mpr (by nlinarith)
  exact (one_sub_pow_le_div (exp_pos _).le hρ1 (by omega) i).trans
    (fixationProb_mem_bounds (by omega) ha hb hc hd hw0 hw1 hα hαγ hγ (hr N hN) i).1

/-- **Moran-type sandwich for fixation in the frequency-dependent Wright–Fisher game.** Let
`f_N = fitA` and `g_N = fitB` be the fitnesses, `ξ_N = xi` the success probabilities and
`p_N(i) = fixationProb N a b c d w i` the fixation probability of strategy `A` from `i`
individuals in the frequency-dependent Wright–Fisher chain on `{0, …, N}`, which moves from `j` to
`Bin(N, ξ_N(j))`. Then:

1. For `N ≥ 2`, positive payoffs `a, b, c, d` and `0 ≤ w ≤ 1`, the chain is absorbing
   (`MathlibExt.Probability.BinomialChain.IsAbsorbing`): `ξ_N(0) = 0`, `ξ_N(N) = 1` and
   `0 < ξ_N(i) < 1` for `1 ≤ i ≤ N - 1`.
2. At `w = 0`, `f_N(i) = g_N(i) = 1` for all `N` and `i`, and the standing assumption
   `StrongSelection a b c d 0 N₀ α γ` fails for all `a, b, c, d, N₀, α, γ`.
3. If `a, b, c, d > 0`, `0 < w ≤ 1`, `a > c` and `b > d`, then
   `StrongSelection a b c d w N₀ α γ` holds for some `N₀`, `α` and `γ`.
4. Let `a, b, c, d > 0`, `0 ≤ w ≤ 1` and `StrongSelection a b c d w N₀ α γ`: `N₀ ≥ 2`,
   `0 < α ≤ γ < 1`, and `α ≤ g_N(i) / f_N(i) ≤ γ` for all `N ≥ N₀` and `1 ≤ i ≤ N - 1`. Let
   `ρ = e^{-2(1-γ)}` and `θ = e^{-2(1-α)/α}`. Then:
   * for every `N ≥ N₀` and every state `i` of `{0, …, N}`,
     `(1 - ρ^i) / (1 - ρ^N) ≤ p_N(i) ≤ (1 - θ^i) / (1 - θ^N)`;
   * for all natural numbers `N` and `i`, these bounds are `moranFixation ρ⁻¹ N i` and
     `moranFixation θ⁻¹ N i`, the fixation probabilities `(1 - r^{-i}) / (1 - r^{-N})` of the
     Moran process with constant fitness ratios `r = ρ⁻¹` and `r = θ⁻¹`
     (`MathlibExt.Biology.PopulationGenetics.Moran.moranFixation`);
   * for every natural number `i ≥ 1`, `liminf_{N → ∞} p_N(i) > 0`, where `p_N(i)` is taken at
     the state `i mod (N + 1)` of `{0, …, N}` (`Fin.ofNat`), which is `i` once `N ≥ i`;
   * for every choice of states `i_N` of `{0, …, N}` with `i_N → ∞`, `p_N(i_N) → 1`;
   * for every `N ≥ N₀`, `p_N` is strictly increasing on `{0, …, N}`;
   * if moreover `w < 1`, `c < a` and `d < b`, then for every `N ≥ N₀` and every
     `1 ≤ i ≤ N - 1`, `p_N(i)` has partial derivatives in each of `a`, `b`, `c`, `d` and `w` at
     `(a, b, c, d, w)`, with `∂p_N(i)/∂b > 0`, `∂p_N(i)/∂c < 0` and `∂p_N(i)/∂w > 0`, and, when
     `N ≥ 3`, `∂p_N(i)/∂a > 0` and `∂p_N(i)/∂d < 0`.

Source: T. Chumley, O. Aydogmus, A. Matzavinos and A. Roitershtein, *Moran-type bounds for the
fixation probability in a frequency-dependent Wright–Fisher model*, arXiv:1609.00838 (2016):
Section 2 (the model, Assumption 2.1, and Assumption 1′ with the dominance read as `a > c` and
`b > d`), Lemma 3.3 and Theorem 3.4 (the bounds), Corollary 3.7 (strict monotonicity in `i`, and
the partial derivatives at the points of `w ∈ (0, 1)`, `a > c > 0`, `b > d > 0` where the standing
assumption covers the given `N`) and Corollary 3.8 (the large-population consequences); published
in J. Math. Biol. 76 (2018), 1–35. The proofs here use neither optional stopping nor a coupling:
they compare sub- and superharmonic functions with the fixation probability
(`MathlibExt.Probability.BinomialChain.one_sub_pow_div_le_fixationProb`,
`MathlibExt.Probability.BinomialChain.fixationProb_le_one_sub_pow_div`) and differentiate the
first-step equations (`MathlibExt.Probability.BinomialChain.exists_hasDerivAt_fixationProb_pos`,
`MathlibExt.Probability.BinomialChain.exists_hasDerivAt_fixationProb_neg`). -/
theorem moranTypeBounds_frequencyDependentWrightFisher :
    (∀ (N : ℕ) (a b c d w : ℝ), 2 ≤ N → 0 < a → 0 < b → 0 < c → 0 < d → 0 ≤ w → w ≤ 1 →
      BinomialChain.IsAbsorbing N fun j => xi N a b c d w j) ∧
    (∀ (N : ℕ) (a b c d : ℝ) (i : ℕ), fitA N a b 0 i = 1 ∧ fitB N c d 0 i = 1) ∧
    (∀ (a b c d : ℝ) (N₀ : ℕ) (α γ : ℝ), ¬ StrongSelection a b c d 0 N₀ α γ) ∧
    (∀ a b c d w : ℝ, 0 < a → 0 < b → 0 < c → 0 < d → 0 < w → w ≤ 1 → c < a → d < b →
      ∃ N₀ α γ, StrongSelection a b c d w N₀ α γ) ∧
    ∀ (a b c d w : ℝ) (N₀ : ℕ) (α γ : ℝ), 0 < a → 0 < b → 0 < c → 0 < d → 0 ≤ w → w ≤ 1 →
      StrongSelection a b c d w N₀ α γ →
      (∀ N, N₀ ≤ N → ∀ i : Fin (N + 1),
        (1 - exp (-2 * (1 - γ)) ^ (i : ℕ)) / (1 - exp (-2 * (1 - γ)) ^ N) ≤
            fixationProb N a b c d w i ∧
          fixationProb N a b c d w i ≤
            (1 - exp (-2 * (1 - α) / α) ^ (i : ℕ)) / (1 - exp (-2 * (1 - α) / α) ^ N)) ∧
      (∀ N i : ℕ,
        MathlibExt.Biology.PopulationGenetics.Moran.moranFixation (exp (-2 * (1 - γ)))⁻¹ N i =
            (1 - exp (-2 * (1 - γ)) ^ i) / (1 - exp (-2 * (1 - γ)) ^ N) ∧
          MathlibExt.Biology.PopulationGenetics.Moran.moranFixation
              (exp (-2 * (1 - α) / α))⁻¹ N i =
            (1 - exp (-2 * (1 - α) / α) ^ i) / (1 - exp (-2 * (1 - α) / α) ^ N)) ∧
      (∀ i : ℕ, 1 ≤ i →
        0 < liminf (fun N => fixationProb N a b c d w (Fin.ofNat (N + 1) i)) atTop) ∧
      (∀ iN : (N : ℕ) → Fin (N + 1), Tendsto (fun N => (iN N : ℕ)) atTop atTop →
        Tendsto (fun N => fixationProb N a b c d w (iN N)) atTop (𝓝 1)) ∧
      (∀ N, N₀ ≤ N → StrictMono (fixationProb N a b c d w)) ∧
      (w < 1 → c < a → d < b → ∀ N, N₀ ≤ N → ∀ i : Fin (N + 1), 0 < (i : ℕ) → (i : ℕ) < N →
        (∃ D, HasDerivAt (fun x => fixationProb N x b c d w i) D a ∧ (3 ≤ N → 0 < D)) ∧
        (∃ D, HasDerivAt (fun x => fixationProb N a x c d w i) D b ∧ 0 < D) ∧
        (∃ D, HasDerivAt (fun x => fixationProb N a b x d w i) D c ∧ D < 0) ∧
        (∃ D, HasDerivAt (fun x => fixationProb N a b c x w i) D d ∧ (3 ≤ N → D < 0)) ∧
        (∃ D, HasDerivAt (fun x => fixationProb N a b c d x i) D w ∧ 0 < D)) := by
  refine ⟨fun N a b c d w hN ha hb hc hd hw0 hw1 => isAbsorbing hN ha hb hc hd hw0 hw1,
    fun N a b c d i => ⟨fitA_zero N a b i, fitB_zero N c d i⟩, not_strongSelection_zero,
    fun a b c d w ha hb hc hd hw0 hw1 hca hdb =>
      exists_strongSelection ha hb hc hd hw0 hw1 hca hdb,
    fun a b c d w N₀ α γ ha hb hc hd hw0 hw1 h => ?_⟩
  have h' := h
  obtain ⟨hN₀, hα, hαγ, hγ, hr⟩ := h'
  have hw : 0 < w := by
    rcases eq_or_lt_of_le hw0 with hw | hw
    · exact absurd (hw ▸ h) (not_strongSelection_zero a b c d N₀ α γ)
    · exact hw
  have hρ0 : 0 < exp (-2 * (1 - γ)) := exp_pos _
  have hρ1 : exp (-2 * (1 - γ)) < 1 := exp_lt_one_iff.mpr (by nlinarith)
  have hθ1 : exp (-2 * (1 - α) / α) < 1 := by
    refine exp_lt_one_iff.mpr ?_
    have : 0 < 2 * (1 - α) / α := by
      have : 0 < 1 - α := by linarith
      positivity
    linarith [show -2 * (1 - α) / α = -(2 * (1 - α) / α) by ring]
  refine ⟨fun N hN i => fixationProb_mem_bounds (by omega) ha hb hc hd hw0 hw1 hα hαγ hγ
      (hr N hN) i,
    fun N i => ⟨moranFixation_inv hρ1 N i, moranFixation_inv hθ1 N i⟩, fun i hi => ?_,
    fun iN hiN => ?_, fun N hN => strictMono_fixationProb (by omega) ha hb hc hd hw0 hw1,
    fun hw1' hca hdb N hN i hi0 hiN => ⟨exists_hasDerivAt_fixationProb_a (by omega) ha hb hc hd
      hw hw1 hi0 hiN, exists_hasDerivAt_fixationProb_b (by omega) ha hb hc hd hw hw1 hi0 hiN,
      exists_hasDerivAt_fixationProb_c (by omega) ha hb hc hd hw hw1 hi0 hiN,
      exists_hasDerivAt_fixationProb_d (by omega) ha hb hc hd hw hw1 hi0 hiN, ?_⟩⟩
  · -- `liminf_N p_N(i) ≥ 1 - ρ^i > 0`
    have hpos : 0 < 1 - exp (-2 * (1 - γ)) ^ i :=
      sub_pos.mpr (pow_lt_one₀ hρ0.le hρ1 (by omega))
    have hev : ∀ᶠ N in atTop,
        1 - exp (-2 * (1 - γ)) ^ i ≤ fixationProb N a b c d w (Fin.ofNat (N + 1) i) := by
      filter_upwards [eventually_ge_atTop (max N₀ i)] with N hN
      have hval : ((Fin.ofNat (N + 1) i : Fin (N + 1)) : ℕ) = i := by
        rw [Fin.val_ofNat, Nat.mod_eq_of_lt (by have := le_of_max_le_right hN; omega)]
      have := one_sub_pow_le_fixationProb ha hb hc hd hw0 hw1 h (le_of_max_le_left hN)
        (Fin.ofNat (N + 1) i)
      rwa [hval] at this
    have hbdd : IsBoundedUnder (· ≤ ·) atTop
        fun N => fixationProb N a b c d w (Fin.ofNat (N + 1) i) := by
      refine isBoundedUnder_of_eventually_le (a := 1) ?_
      filter_upwards [eventually_ge_atTop (max N₀ 2)] with N hN
      exact BinomialChain.fixationProb_le_one
        (isAbsorbing (le_of_max_le_right hN) ha hb hc hd hw0 hw1) _
    exact hpos.trans_le (le_liminf_of_le hbdd.isCoboundedUnder_ge hev)
  · -- squeeze between `1 - ρ^{i_N}` and `1`
    have hlow : Tendsto (fun N => 1 - exp (-2 * (1 - γ)) ^ (iN N : ℕ)) atTop (𝓝 1) := by
      have := ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ0.le hρ1).comp hiN).const_sub 1
      simpa using this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop N₀] with N hN
      exact one_sub_pow_le_fixationProb ha hb hc hd hw0 hw1 h hN (iN N)
    · filter_upwards [eventually_ge_atTop (max N₀ 2)] with N hN
      exact BinomialChain.fixationProb_le_one
        (isAbsorbing (le_of_max_le_right hN) ha hb hc hd hw0 hw1) _
  · -- `∂p_N(i)/∂w > 0`: the standing assumption at `N` gives `g_N < f_N` at the interior states
    obtain ⟨D, hD, hDpos⟩ := exists_hasDerivAt_fixationProb_w (by omega) ha hb hc hd hw hw1' hi0 hiN
    refine ⟨D, hD, hDpos fun j hj1 hjN => ?_⟩
    have hf := fitA_pos (by omega) ha hb hw0 hw1 hj1 hjN.le (a := a) (b := b) (N := N)
    have := (hr N hN j hj1 hjN).2
    rw [div_le_iff₀ hf] at this
    nlinarith

end Domains.Biology.Ecology.FrequencyDependentWrightFisher
