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
the success probabilities lie between those of Wright–Fisher chains with constant fitness ratios
`γ` and `α`, and Moran's bounds for binomial chains give the sandwich
`(1 - ρ^i) / (1 - ρ^N) ≤ p_N(i) ≤ (1 - θ^i) / (1 - θ^N)`, `ρ = e^{-2(1-γ)}`,
`θ = e^{-2(1-α)/α}`, between two fixation probabilities of the Moran process with constant
fitness (`MathlibExt.Biology.PopulationGenetics.Moran.moranFixation`).

## Main results

* `fitA`, `fitB`, `xi`, `fixationProb`: the model.
* `StrongSelection`: the standing assumption.
* `moranTypeBounds_frequencyDependentWrightFisher`: the standing assumption holds when `A`
  strictly dominates and fails at `w = 0`; under it, the Moran-type sandwich, its large-population
  consequences, strict monotonicity in the initial state, and the signs of the partial derivatives
  in the payoffs and the selection parameter.

## References

* T. Chumley, O. Aydogmus, A. Matzavinos and A. Roitershtein, *Moran-type bounds for the fixation
  probability in a frequency-dependent Wright–Fisher model*, arXiv:1609.00838 (2016), Section 2
  (the model and Assumption 2.1), Lemma 3.3, Theorem 3.4 and Corollary 3.7; published in
  J. Math. Biol. 76 (2018), 1–35 (Theorem 5, Lemma 4, Corollaries 8 and 9).
* L. A. Imhof and M. A. Nowak, *Evolutionary game dynamics in a Wright–Fisher process*, J. Math.
  Biol. 52 (2006), 667–681 (the model).
-/

@[expose] public section

open Finset Filter Topology Real
open MathlibExt.Probability

namespace Domains.Biology.Ecology.FrequencyDependentWrightFisher

/-- **Fitness of strategy `A` in the frequency-dependent Wright–Fisher game.** For a population of
`N` individuals of which `i` play `A`, payoffs `a` (`A` against `A`) and `b` (`A` against `B`) and
selection parameter `w`,
`f_N(i) = 1 - w + w (a (i - 1) + b (N - i)) / (N - 1)`: the expected payoff of an `A` individual
against a uniformly chosen other member of the population, weighted by `w`. It is defined for all
real inputs, with Lean's convention `x / 0 = 0` at `N = 1`; the model uses `N ≥ 2` and
`w ∈ [0, 1]`. -/
noncomputable def fitA (N : ℕ) (a b w : ℝ) (i : ℕ) : ℝ :=
  1 - w + w * ((a * ((i : ℝ) - 1) + b * ((N : ℝ) - i)) / ((N : ℝ) - 1))

/-- **Fitness of strategy `B` in the frequency-dependent Wright–Fisher game.** For a population of
`N` individuals of which `i` play `A`, payoffs `c` (`B` against `A`) and `d` (`B` against `B`) and
selection parameter `w`,
`g_N(i) = 1 - w + w (c i + d (N - i - 1)) / (N - 1)`: the expected payoff of a `B` individual
against a uniformly chosen other member of the population, weighted by `w`. It is defined for all
real inputs, with Lean's convention `x / 0 = 0` at `N = 1`; the model uses `N ≥ 2` and
`w ∈ [0, 1]`. -/
noncomputable def fitB (N : ℕ) (c d w : ℝ) (i : ℕ) : ℝ :=
  1 - w + w * ((c * (i : ℝ) + d * ((N : ℝ) - i - 1)) / ((N : ℝ) - 1))

/-- **Success probability of the frequency-dependent Wright–Fisher chain.** With `i` individuals
playing `A` out of `N`,
`ξ_N(i) = i f_N(i) / (i f_N(i) + (N - i) g_N(i))`, where `f_N = fitA` and `g_N = fitB`: each of
the `N` individuals of the next generation independently plays `A` with this probability. It is
defined for all real inputs, with Lean's convention `x / 0 = 0`. -/
noncomputable def xi (N : ℕ) (a b c d w : ℝ) (i : ℕ) : ℝ :=
  (i : ℝ) * fitA N a b w i / ((i : ℝ) * fitA N a b w i + ((N : ℝ) - i) * fitB N c d w i)

/-- **Fixation probability of strategy `A` in the frequency-dependent Wright–Fisher game.** For
`i : Fin (N + 1)`, `p_N(i)` is `MathlibExt.Probability.BinomialChain.fixationProb` of the binomial
chain on `{0, …, N}` whose success probability at state `j` is `ξ_N(j)` (`xi`): the limit of the
`n`-step transition weights from `i` to `N`. For positive payoffs, `w ∈ [0, 1]` and `N ≥ 2`, this
chain is the Wright–Fisher chain moving from `j` to `Bin(N, ξ_N(j))`, its states `0` and `N`
absorb, and `p_N(i)` is the probability that `A` fixes, starting from `i` individuals playing
`A`. -/
noncomputable def fixationProb (N : ℕ) (a b c d w : ℝ) (i : Fin (N + 1)) : ℝ :=
  BinomialChain.fixationProb N (fun j => xi N a b c d w j) i

/-- **Strong selection for strategy `A` in the frequency-dependent Wright–Fisher game.** The
standing assumption of Chumley, Aydogmus, Matzavinos and Roitershtein: `N₀ ≥ 2`,
`0 < α ≤ γ < 1`, and `α ≤ g_N(i) / f_N(i) ≤ γ` for every `N ≥ N₀` and every `1 ≤ i ≤ N - 1`, where
`f_N = fitA` and `g_N = fitB` are the fitnesses with payoffs `a, b, c, d` and selection
parameter `w`. -/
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

-- The fitness of `A` is positive at the states `1 ≤ i ≤ N`.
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

-- The fitness of `B` is positive at the states `0 ≤ i ≤ N - 1`.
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

-- At an interior state the success probability lies in `(0, 1)`.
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

-- The success probability in terms of the fitness ratio `g_N(i) / f_N(i)`.
theorem xi_eq_ratio {i : ℕ} (hf : fitA N a b w i ≠ 0) :
    xi N a b c d w i = (i : ℝ) / (i + ((N : ℝ) - i) * (fitB N c d w i / fitA N a b w i)) := by
  have hden : (i : ℝ) + ((N : ℝ) - i) * (fitB N c d w i / fitA N a b w i) =
      ((i : ℝ) * fitA N a b w i + ((N : ℝ) - i) * fitB N c d w i) / fitA N a b w i := by
    field_simp
  rw [xi, hden, div_div_eq_mul_div]

-- A fitness ratio `g_N(i) / f_N(i) ≤ γ` bounds the success probability from below by that of the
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

-- A fitness ratio `α ≤ g_N(i) / f_N(i)` bounds the success probability from above by that of the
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

-- `f_N` and `g_N` are affine in the number of `A` individuals.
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

-- The denominator of `ξ_N(i)` is positive at every state `0 ≤ i ≤ N`.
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

-- The success probability increases strictly with the number of `A` individuals.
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

-- The success probabilities form a strictly increasing function of the state.
theorem strictMono_xi (hN : 2 ≤ N) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hw0 : 0 ≤ w) (hw1 : w ≤ 1) : StrictMono fun j : Fin (N + 1) => xi N a b c d w j := by
  refine Fin.strictMono_iff_lt_succ.mpr fun k => ?_
  simp only [Fin.val_castSucc, Fin.val_succ]
  exact xi_lt_xi_succ hN ha hb hc hd hw0 hw1 k.2

/-! ### The sandwich and monotonicity in the initial state -/

-- With fitness ratios in `[α, γ]` at the interior states of a population of `N ≥ 2`, the
-- fixation probability lies between the two Moran-type bounds.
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

-- The fixation probability increases strictly with the initial number of `A` individuals.
theorem strictMono_fixationProb (hN : 2 ≤ N) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) : StrictMono (fixationProb N a b c d w) :=
  BinomialChain.strictMono_fixationProb (isAbsorbing hN ha hb hc hd hw0 hw1)
    (strictMono_xi hN ha hb hc hd hw0 hw1)

end Domains.Biology.Ecology.FrequencyDependentWrightFisher
