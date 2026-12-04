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

-- The sign of the derivative of `ξ_N(i)` is that of `F' g - f G'`.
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

-- The derivative of `ξ_N(i)` is a positive multiple of `F' g - f G'`.
private theorem xi_deriv_factor {N i : ℕ} (hi0 : 0 < i) (hiN : i < N) (X : ℝ) {den : ℝ}
    (hden : 0 < den) :
    0 < (i : ℝ) * ((N : ℝ) - i) / den ^ 2 ∧
      (i : ℝ) * ((N : ℝ) - i) * X / den ^ 2 = (i : ℝ) * ((N : ℝ) - i) / den ^ 2 * X := by
  have hi : (0 : ℝ) < i := by exact_mod_cast hi0
  have hNi : (0 : ℝ) < (N : ℝ) - i := by
    have : (i : ℝ) < N := by exact_mod_cast hiN
    linarith
  exact ⟨by positivity, by ring⟩

-- The partial derivative in `a`: it exists, and it is positive when `N ≥ 3`.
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

-- The partial derivative in `b` exists and is positive.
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

-- The partial derivative in `c` exists and is negative.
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

-- The partial derivative in `d`: it exists, and it is negative when `N ≥ 3`.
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

-- The partial derivative in `w` exists for `0 < w < 1`, and it is positive when `g_N < f_N` at
-- every interior state.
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

end Domains.Biology.Ecology.FrequencyDependentWrightFisher
