/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.IsothermalTheorem
public import MathlibExt.Probability.MarkovChain.AbsorptionProbability
public import MathlibExt.Probability.MarkovChain.BirthDeathAbsorption
public import Mathlib.Basic.Real.Basic
import MathlibExt.Order.SequenceChord
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Graph shapes of the fixation probability in the two-strategy Moran game

A population of `N ≥ 2` individuals plays a game with positive pay-off matrix `!![a, b; c, d]`:
an individual of type `A` scores `a` against `A` and `b` against `B`, one of type `B` scores `c`
against `A` and `d` against `B`. With `i` individuals of type `A` and intensity of selection
`w ∈ [0, 1]`, the fitnesses are `f i = 1 - w + w (a (i-1) + b (N-i)) / (N-1)` (`fitA`) and
`g i = 1 - w + w (c i + d (N-i-1)) / (N-1)` (`fitB`), both positive at the states where the two
types meet. In the Moran process one individual reproduces with probability proportional to its
fitness and one dies uniformly at random, so the number of `A` individuals moves up with
probability `α i` (`up`) and down with probability `β i` (`down`), and `gameMatrix` is the
transition matrix of this birth–death chain on `{0, …, N}`. Writing `r i = f i / g i` (`ratio`),
the probability that `A` fixes from `i` individuals is `π i = S i / S N` (`fixation`), where `S`
is the scale function `MathlibExt.Probability.BirthDeathChain.scale` of the chain, whose
increments are `∏_{k ≤ j} r k⁻¹`; the definitions accept any real parameters, and these readings
of them need the hypotheses above.

Under those hypotheses `ratio` is a ratio of two affine functions of `i`, so `r i - 1` changes
sign at most once as `i` runs over `1, …, N - 1`; the increments `d i = π i - π (i-1)` satisfy
`d (i+1) = r i⁻¹ d i`, so they are monotone or unimodal, and the shape of the graph of `π`
follows from the comparison of a sequence with the chord through its endpoints
(`MathlibExt.Order.SequenceChord`).

## Main results

* `moranGame_fixation_graph_shapes`: for `N ≥ 2`, positive pay-offs and `w ∈ [0, 1]`, the
  fixation probability of the two-strategy Moran game, the eight evolutionary scenarios of
  Taylor, Fudenberg, Sasaki and Nowak, and the shape of the graph of `i ↦ π i` in each of them.

## References

* E. P. Souza, E. M. Ferreira and A. G. M. Neves, *Fixation probabilities for the Moran process
  in evolutionary games with two strategies: graph shapes and large population asymptotics*,
  arXiv:1805.00117 (2018), Sections 2 and 3 and Appendix A; published as J. Math. Biol. 78
  (2019), 1033–1065.
* C. Taylor, D. Fudenberg, A. Sasaki and M. A. Nowak, *Evolutionary game dynamics in finite
  populations*, Bull. Math. Biol. 66 (2004), 1621–1644.
-/

@[expose] public section

open Filter Finset
open scoped Topology

namespace Domains.Biology.Ecology.MoranGameGraphShapes

open MathlibExt.Probability.BirthDeathChain

/-- **Fitness of an `A` individual in the two-strategy Moran game.** In a population of `N`
individuals with pay-off matrix `!![a, b; c, d]`, intensity of selection `w` and `i` individuals
of type `A`, an `A` individual meets the `N - 1` others, so it scores
`a (i-1) / (N-1) + b (N-i) / (N-1)`, and its fitness is
`f i = 1 - w + w (a (i-1) / (N-1) + b (N-i) / (N-1))`. The definition accepts any real
parameters, with Lean's convention `x / 0 = 0` at `N = 1`.

Source: E. P. Souza, E. M. Ferreira and A. G. M. Neves, "Fixation probabilities for the Moran
process in evolutionary games with two strategies: graph shapes and large population
asymptotics", arXiv:1805.00117 (2018), Section 2, Eq. (2). -/
noncomputable def fitA (N : ℕ) (a b w : ℝ) (i : ℕ) : ℝ :=
  1 - w + w * (a * ((i : ℝ) - 1) / ((N : ℝ) - 1) + b * ((N : ℝ) - i) / ((N : ℝ) - 1))

/-- **Fitness of a `B` individual in the two-strategy Moran game.** In a population of `N`
individuals with pay-off matrix `!![a, b; c, d]`, intensity of selection `w` and `i` individuals
of type `A`, a `B` individual meets the `N - 1` others, so it scores
`c i / (N-1) + d (N-i-1) / (N-1)`, and its fitness is
`g i = 1 - w + w (c i / (N-1) + d (N-i-1) / (N-1))`. The definition accepts any real parameters,
with Lean's convention `x / 0 = 0` at `N = 1`.

Source: E. P. Souza, E. M. Ferreira and A. G. M. Neves, "Fixation probabilities for the Moran
process in evolutionary games with two strategies: graph shapes and large population
asymptotics", arXiv:1805.00117 (2018), Section 2, Eq. (3). -/
noncomputable def fitB (N : ℕ) (c d w : ℝ) (i : ℕ) : ℝ :=
  1 - w + w * (c * (i : ℝ) / ((N : ℝ) - 1) + d * ((N : ℝ) - i - 1) / ((N : ℝ) - 1))

/-- **Relative fitness of `A` in the two-strategy Moran game.** With `i` individuals of type `A`,
`r i = f i / g i`, the fitness of an `A` individual divided by that of a `B` individual. The
definition accepts any real parameters, with Lean's convention `x / 0 = 0`.

Source: E. P. Souza, E. M. Ferreira and A. G. M. Neves, "Fixation probabilities for the Moran
process in evolutionary games with two strategies: graph shapes and large population
asymptotics", arXiv:1805.00117 (2018), Section 2, Eq. (9). -/
noncomputable def ratio (N : ℕ) (a b c d w : ℝ) (i : ℕ) : ℝ := fitA N a b w i / fitB N c d w i

/-- **Up-step probability of the two-strategy Moran game.** From `i` individuals of type `A`, one
individual reproduces with probability proportional to its fitness and one dies uniformly at
random, so for positive pay-offs, an intensity of selection `w ∈ [0, 1]` and `N ≥ 2` the number
of `A` individuals increases by one with probability
`α i = i f i / (i f i + (N - i) g i) · (N - i) / N`. The definition accepts any real parameters,
with Lean's convention `x / 0 = 0`.

Source: E. P. Souza, E. M. Ferreira and A. G. M. Neves, "Fixation probabilities for the Moran
process in evolutionary games with two strategies: graph shapes and large population
asymptotics", arXiv:1805.00117 (2018), Section 2, Eq. (5). -/
noncomputable def up (N : ℕ) (a b c d w : ℝ) (i : ℕ) : ℝ :=
  (i : ℝ) * fitA N a b w i / ((i : ℝ) * fitA N a b w i + ((N : ℝ) - i) * fitB N c d w i) *
    (((N : ℝ) - i) / N)

/-- **Down-step probability of the two-strategy Moran game.** From `i` individuals of type `A`,
one individual reproduces with probability proportional to its fitness and one dies uniformly at
random, so for positive pay-offs, an intensity of selection `w ∈ [0, 1]` and `N ≥ 2` the number
of `A` individuals decreases by one with probability
`β i = (N - i) g i / (i f i + (N - i) g i) · i / N`. The definition accepts any real parameters,
with Lean's convention `x / 0 = 0`.

Source: E. P. Souza, E. M. Ferreira and A. G. M. Neves, "Fixation probabilities for the Moran
process in evolutionary games with two strategies: graph shapes and large population
asymptotics", arXiv:1805.00117 (2018), Section 2, Eq. (6). -/
noncomputable def down (N : ℕ) (a b c d w : ℝ) (i : ℕ) : ℝ :=
  ((N : ℝ) - i) * fitB N c d w i / ((i : ℝ) * fitA N a b w i + ((N : ℝ) - i) * fitB N c d w i) *
    ((i : ℝ) / N)

/-- **Transition matrix of the two-strategy Moran game.** On the states `{0, 1, …, N}`, the
number of individuals of type `A` moves from `i` to `i + 1` with probability `α i` (`up`), to
`i - 1` with probability `β i` (`down`), stays at `i` with probability `1 - α i - β i`, and moves
nowhere else; the endpoints `0` and `N` absorb. The definition accepts any real parameters; for
positive pay-offs `a`, `b`, `c`, `d`, an intensity of selection `w ∈ [0, 1]` and `N ≥ 2` it is a
stochastic matrix.

Source: E. P. Souza, E. M. Ferreira and A. G. M. Neves, "Fixation probabilities for the Moran
process in evolutionary games with two strategies: graph shapes and large population
asymptotics", arXiv:1805.00117 (2018), Section 2, Eqs. (5)–(7). -/
noncomputable def gameMatrix (N : ℕ) (a b c d w : ℝ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.of (prob (up N a b c d w) (down N a b c d w) N)

/-- **Fixation probability of `A` in the two-strategy Moran game.** From `i` individuals of type
`A`, `π i = S i / S N`, where `S` is the scale function
`MathlibExt.Probability.BirthDeathChain.scale` of the chain,
`S i = ∑_{k < i} ∏_{m=1}^{k} β m / α m` with `β m / α m = r m⁻¹`; so `π 0 = 0`, `π N = 1` and
`π 1 = (1 + ∑_{j=1}^{N-1} ∏_{k=1}^{j} r k⁻¹)⁻¹`. The definition accepts any real parameters, with
Lean's convention `x / 0 = 0`; for positive pay-offs, `w ∈ [0, 1]` and `N ≥ 2` it is the
probability that the type `A` fixes, that is, the limit of the probability that the chain
`gameMatrix N a b c d w` started at `i` is at `N` after `n` steps
(`moranGame_fixation_graph_shapes`).

Source: E. P. Souza, E. M. Ferreira and A. G. M. Neves, "Fixation probabilities for the Moran
process in evolutionary games with two strategies: graph shapes and large population
asymptotics", arXiv:1805.00117 (2018), Section 2, Eqs. (11) and (12). -/
noncomputable def fixation (N : ℕ) (a b c d w : ℝ) (i : ℕ) : ℝ :=
  scale (up N a b c d w) (down N a b c d w) i / scale (up N a b c d w) (down N a b c d w) N

/-- **Increments of the fixation probability of the two-strategy Moran game.** The discrete
derivative `d i = π i - π (i-1)` of the fixation probability `π` (`fixation`) of the type `A`,
with the truncated subtraction of `ℕ`, so that its value at `i = 0` is `π 0 - π 0 = 0`.

Source: E. P. Souza, E. M. Ferreira and A. G. M. Neves, "Fixation probabilities for the Moran
process in evolutionary games with two strategies: graph shapes and large population
asymptotics", arXiv:1805.00117 (2018), Section 2, Eq. (8). -/
noncomputable def increment (N : ℕ) (a b c d w : ℝ) (i : ℕ) : ℝ :=
  fixation N a b c d w i - fixation N a b c d w (i - 1)

variable {N : ℕ} {a b c d w : ℝ}

/-! ### The model is a birth–death chain with absorbing endpoints -/

-- The fitness of an `A` individual is positive at the states `1 ≤ i ≤ N`.
theorem fitA_pos (hN : 2 ≤ N) (ha : 0 < a) (hb : 0 < b) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) {i : ℕ}
    (hi0 : 1 ≤ i) (hiN : i ≤ N) : 0 < fitA N a b w i := by
  have hN1 : (1 : ℝ) < N := by exact_mod_cast hN.trans_eq' (by norm_num)
  have hden : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast hi0
  have hiN' : (i : ℝ) ≤ N := by exact_mod_cast hiN
  have h1 : 0 ≤ a * ((i : ℝ) - 1) / ((N : ℝ) - 1) := by
    apply div_nonneg _ hden.le
    nlinarith
  have h2 : 0 ≤ b * ((N : ℝ) - i) / ((N : ℝ) - 1) := by
    apply div_nonneg _ hden.le
    nlinarith
  rcases lt_or_eq_of_le hw1 with hw | rfl
  · unfold fitA
    nlinarith
  · -- with `w = 1` the fitness is the pay-off, and one of its two terms is positive
    rcases eq_or_lt_of_le hi1 with hi | hi
    · have hNi : (0 : ℝ) < (N : ℝ) - i := by rw [← hi]; linarith
      have : 0 < b * ((N : ℝ) - i) / ((N : ℝ) - 1) := by positivity
      unfold fitA
      linarith
    · have : 0 < a * ((i : ℝ) - 1) / ((N : ℝ) - 1) := by
        apply div_pos _ hden
        nlinarith
      unfold fitA
      linarith

-- The fitness of a `B` individual is positive at the states `0 ≤ i ≤ N - 1`.
theorem fitB_pos (hN : 2 ≤ N) (hc : 0 < c) (hd : 0 < d) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) {i : ℕ}
    (hiN : i < N) : 0 < fitB N c d w i := by
  have hN1 : (1 : ℝ) < N := by exact_mod_cast hN.trans_eq' (by norm_num)
  have hden : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have hiN' : (i : ℝ) + 1 ≤ N := by exact_mod_cast hiN
  have h1 : 0 ≤ c * (i : ℝ) / ((N : ℝ) - 1) := by positivity
  have h2 : 0 ≤ d * ((N : ℝ) - i - 1) / ((N : ℝ) - 1) := by
    apply div_nonneg _ hden.le
    nlinarith
  rcases lt_or_eq_of_le hw1 with hw | rfl
  · unfold fitB
    nlinarith
  · rcases eq_or_lt_of_le hi0 with hi | hi
    · have : 0 < d * ((N : ℝ) - i - 1) / ((N : ℝ) - 1) := by
        apply div_pos _ hden
        nlinarith
      unfold fitB
      linarith
    · have : 0 < c * (i : ℝ) / ((N : ℝ) - 1) := by positivity
      unfold fitB
      linarith

-- The total weight `i f i + (N - i) g i` of the reproduction step is positive at every state.
theorem denom_pos (hN : 2 ≤ N) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (hw0 : 0 ≤ w)
    (hw1 : w ≤ 1) {i : ℕ} (hiN : i ≤ N) :
    0 < (i : ℝ) * fitA N a b w i + ((N : ℝ) - i) * fitB N c d w i := by
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have hiN' : (i : ℝ) ≤ N := by exact_mod_cast hiN
  rcases Nat.eq_zero_or_pos i with rfl | hipos
  · have hg := fitB_pos (c := c) (d := d) (w := w) hN hc hd hw0 hw1 (i := 0) (by omega)
    have hNpos : (0 : ℝ) < N := by
      have : (2 : ℝ) ≤ N := by exact_mod_cast hN
      linarith
    simpa using by nlinarith
  · have hf := fitA_pos (a := a) (b := b) (w := w) hN ha hb hw0 hw1 hipos hiN
    rcases eq_or_lt_of_le hiN with rfl | hlt
    · have : (i : ℝ) - i = 0 := by ring
      have hipos' : (0 : ℝ) < i := by exact_mod_cast hipos
      nlinarith
    · have hg := fitB_pos (c := c) (d := d) (w := w) hN hc hd hw0 hw1 hlt
      have hipos' : (0 : ℝ) < i := by exact_mod_cast hipos
      have hlt' : (i : ℝ) < N := by exact_mod_cast hlt
      nlinarith

-- The up-step probability vanishes at the two absorbing states.
@[simp] theorem up_zero : up N a b c d w 0 = 0 := by simp [up]

@[simp] theorem up_last : up N a b c d w N = 0 := by simp [up]

-- The down-step probability vanishes at the two absorbing states.
@[simp] theorem down_zero : down N a b c d w 0 = 0 := by simp [down]

@[simp] theorem down_last : down N a b c d w N = 0 := by simp [down]

-- The up- and down-step probabilities are positive at the interior states.
theorem up_pos (hN : 2 ≤ N) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (hw0 : 0 ≤ w)
    (hw1 : w ≤ 1) {i : ℕ} (hi0 : 0 < i) (hiN : i < N) : 0 < up N a b c d w i := by
  have hf := fitA_pos (a := a) (b := b) (w := w) hN ha hb hw0 hw1 hi0 hiN.le
  have hD := denom_pos hN ha hb hc hd hw0 hw1 hiN.le
  have hi0' : (0 : ℝ) < i := by exact_mod_cast hi0
  have hiN' : (i : ℝ) < N := by exact_mod_cast hiN
  have hNi : (0 : ℝ) < (N : ℝ) - i := by linarith
  have hNpos : (0 : ℝ) < N := by linarith
  unfold up
  positivity

theorem down_pos (hN : 2 ≤ N) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (hw0 : 0 ≤ w)
    (hw1 : w ≤ 1) {i : ℕ} (hi0 : 0 < i) (hiN : i < N) : 0 < down N a b c d w i := by
  have hg := fitB_pos (c := c) (d := d) (w := w) hN hc hd hw0 hw1 hiN
  have hD := denom_pos hN ha hb hc hd hw0 hw1 hiN.le
  have hi0' : (0 : ℝ) < i := by exact_mod_cast hi0
  have hiN' : (i : ℝ) < N := by exact_mod_cast hiN
  have hNi : (0 : ℝ) < (N : ℝ) - i := by linarith
  have hNpos : (0 : ℝ) < N := by linarith
  unfold down
  positivity

-- The up- and down-step probabilities are nonnegative at every state.
theorem up_nonneg (hN : 2 ≤ N) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (hw0 : 0 ≤ w)
    (hw1 : w ≤ 1) {i : ℕ} (hiN : i ≤ N) : 0 ≤ up N a b c d w i := by
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · simp
  rcases eq_or_lt_of_le hiN with rfl | hlt
  · simp
  · exact (up_pos hN ha hb hc hd hw0 hw1 hi0 hlt).le

theorem down_nonneg (hN : 2 ≤ N) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hw0 : 0 ≤ w) (hw1 : w ≤ 1) {i : ℕ} (hiN : i ≤ N) : 0 ≤ down N a b c d w i := by
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · simp
  rcases eq_or_lt_of_le hiN with rfl | hlt
  · simp
  · exact (down_pos hN ha hb hc hd hw0 hw1 hi0 hlt).le

-- The chain stays put with a nonnegative probability: `α i + β i ≤ 1` at every state.
theorem up_add_down_le_one (hN : 2 ≤ N) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hw0 : 0 ≤ w) (hw1 : w ≤ 1) {i : ℕ} (hiN : i ≤ N) :
    up N a b c d w i + down N a b c d w i ≤ 1 := by
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · simp
  rcases eq_or_lt_of_le hiN with rfl | hlt
  · simp
  have hf := fitA_pos (a := a) (b := b) (w := w) hN ha hb hw0 hw1 hi0 hiN
  have hg := fitB_pos (c := c) (d := d) (w := w) hN hc hd hw0 hw1 hlt
  have hD := denom_pos hN ha hb hc hd hw0 hw1 hiN
  have hi0' : (0 : ℝ) < i := by exact_mod_cast hi0
  have hlt' : (i : ℝ) < N := by exact_mod_cast hlt
  have hNpos : (0 : ℝ) < N := by linarith
  unfold up down
  rw [div_mul_div_comm, div_mul_div_comm, ← add_div, div_le_one (by positivity)]
  nlinarith [sq_nonneg ((i : ℝ)), sq_nonneg ((N : ℝ) - i), mul_pos hi0' hf,
    mul_pos (sub_pos.2 hlt') hg]

-- The relative fitness turns the down-step probability into the up-step probability:
-- `r i β i = α i` at the interior states.
theorem ratio_mul_down (hN : 2 ≤ N) (hc : 0 < c) (hd : 0 < d)
    (hw0 : 0 ≤ w) (hw1 : w ≤ 1) {i : ℕ} (hiN : i < N) :
    ratio N a b c d w i * down N a b c d w i = up N a b c d w i := by
  have hg := fitB_pos (c := c) (d := d) (w := w) hN hc hd hw0 hw1 hiN
  unfold ratio up down
  field_simp

-- The ratio of the down- and up-step probabilities is `r i⁻¹` at the interior states.
theorem down_div_up (hN : 2 ≤ N) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hw0 : 0 ≤ w) (hw1 : w ≤ 1) {i : ℕ} (hi0 : 0 < i) (hiN : i < N) :
    down N a b c d w i / up N a b c d w i = (ratio N a b c d w i)⁻¹ := by
  have hup := up_pos hN ha hb hc hd hw0 hw1 hi0 hiN
  have hdown := down_pos hN ha hb hc hd hw0 hw1 hi0 hiN
  have hr := ratio_mul_down (a := a) (b := b) hN hc hd hw0 hw1 hiN
  rw [← hr, mul_comm, ← div_div, div_self hdown.ne', one_div]

/-! ### The chain, its absorbing endpoints and its fixation probability -/

-- The state `0`, where the type `A` is absent, absorbs.
theorem gameMatrix_zero_zero : gameMatrix N a b c d w 0 0 = 1 := by
  change prob (up N a b c d w) (down N a b c d w) N 0 0 = 1
  rw [prob_zero up_zero down_zero]
  simp

-- The state `N`, where the type `A` is fixed, absorbs.
theorem gameMatrix_last_last : gameMatrix N a b c d w (Fin.last N) (Fin.last N) = 1 := by
  change prob (up N a b c d w) (down N a b c d w) N (Fin.last N) (Fin.last N) = 1
  rw [prob_last up_last down_last]
  simp

-- The fixation probability vanishes when the type `A` is absent.
theorem fixation_zero : fixation N a b c d w 0 = 0 := by simp [fixation, scale_zero]

-- One increment of the fixation probability: `π (i+1) - π i = ρ i / S N`.
theorem fixation_succ_sub (i : ℕ) :
    fixation N a b c d w (i + 1) - fixation N a b c d w i =
      rho (up N a b c d w) (down N a b c d w) i /
        scale (up N a b c d w) (down N a b c d w) N := by
  unfold fixation
  rw [div_sub_div_same, scale_succ]
  ring_nf

section Chain

variable (hN : 2 ≤ N) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (hw0 : 0 ≤ w)
  (hw1 : w ≤ 1)

include hN ha hb hc hd hw0 hw1

-- The up- and down-step probabilities are positive at the interior states.
theorem up_down_pos : ∀ m, 0 < m → m < N → 0 < up N a b c d w m ∧ 0 < down N a b c d w m :=
  fun _ hm0 hmN => ⟨up_pos hN ha hb hc hd hw0 hw1 hm0 hmN, down_pos hN ha hb hc hd hw0 hw1 hm0 hmN⟩

-- The transition matrix of the game is stochastic.
theorem gameMatrix_mem_rowStochastic :
    gameMatrix N a b c d w ∈ Matrix.rowStochastic ℝ (Fin (N + 1)) := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  constructor
  · intro i j
    have hiN : (i : ℕ) ≤ N := Nat.lt_succ_iff.1 i.2
    change 0 ≤ prob (up N a b c d w) (down N a b c d w) N i j
    unfold prob
    split_ifs
    · exact up_nonneg hN ha hb hc hd hw0 hw1 hiN
    · exact down_nonneg hN ha hb hc hd hw0 hw1 hiN
    · linarith [up_add_down_le_one hN ha hb hc hd hw0 hw1 hiN]
    · exact le_rfl
  · intro i
    have hiN : (i : ℕ) ≤ N := Nat.lt_succ_iff.1 i.2
    change ∑ j, prob (up N a b c d w) (down N a b c d w) N i j = 1
    rcases Nat.eq_zero_or_pos (i : ℕ) with hi0 | hi0
    · have hi : i = 0 := Fin.ext hi0
      subst hi
      rw [Finset.sum_congr rfl fun j _ => prob_zero up_zero down_zero j]
      simp
    rcases eq_or_lt_of_le hiN with hiN' | hlt
    · have hi : i = Fin.last N := Fin.ext (by simpa using hiN')
      subst hi
      rw [Finset.sum_congr rfl fun j _ => prob_last up_last down_last j]
      simp
    · have := sum_prob_mul (a := up N a b c d w) (b := down N a b c d w) i hi0 hlt (fun _ => 1)
      simpa using this

-- From every state with at least one `A` individual, the chain reaches the state `N` with
-- positive probability.
theorem exists_pow_pos_last (i : Fin (N + 1)) (hi : 0 < (i : ℕ)) :
    ∃ n, 0 < (gameMatrix N a b c d w ^ n) i (Fin.last N) := by
  have hP := gameMatrix_mem_rowStochastic hN ha hb hc hd hw0 hw1
  suffices key : ∀ k, ∀ i : Fin (N + 1), (i : ℕ) + k = N → 0 < (i : ℕ) →
      0 < (gameMatrix N a b c d w ^ k) i (Fin.last N) from
    ⟨N - (i : ℕ), key _ i (by omega) hi⟩
  intro k
  induction k with
  | zero =>
    intro i hik _
    have : i = Fin.last N := Fin.ext (by simpa using hik)
    subst this
    simp
  | succ k ih =>
    intro i hik hi0
    have hiN : (i : ℕ) < N := by omega
    set j : Fin (N + 1) := ⟨(i : ℕ) + 1, by omega⟩ with hj
    have hjk : (j : ℕ) + k = N := by simp [hj]; omega
    have hstep : 0 < gameMatrix N a b c d w i j := by
      have hval : prob (up N a b c d w) (down N a b c d w) N i j = up N a b c d w i := by
        unfold prob
        simp [hj]
      change 0 < prob (up N a b c d w) (down N a b c d w) N i j
      rw [hval]
      exact up_pos hN ha hb hc hd hw0 hw1 hi0 hiN
    have hrest := ih j hjk (by simp [hj])
    rw [pow_succ', Matrix.mul_apply]
    calc (0 : ℝ) < gameMatrix N a b c d w i j * (gameMatrix N a b c d w ^ k) j (Fin.last N) :=
          mul_pos hstep hrest
      _ ≤ ∑ l, gameMatrix N a b c d w i l * (gameMatrix N a b c d w ^ k) l (Fin.last N) :=
          Finset.single_le_sum
            (f := fun l => gameMatrix N a b c d w i l * (gameMatrix N a b c d w ^ k) l (Fin.last N))
            (fun l _ => mul_nonneg (Matrix.nonneg_of_mem_rowStochastic hP)
              (Matrix.nonneg_of_mem_rowStochastic (pow_mem hP k))) (Finset.mem_univ j)

-- The scale function of the chain is positive at the states `1 ≤ i ≤ N`.
theorem scale_pos_of_le {i : ℕ} (hi0 : 0 < i) (hiN : i ≤ N) :
    0 < scale (up N a b c d w) (down N a b c d w) i :=
  scale_pos (up_down_pos hN ha hb hc hd hw0 hw1) hi0 hiN

-- The fixation probability is one when the type `A` is already fixed.
theorem fixation_last : fixation N a b c d w N = 1 := by
  have := scale_pos_of_le hN ha hb hc hd hw0 hw1 (i := N) (by omega) le_rfl
  simp [fixation, div_self this.ne']

-- The increments of the fixation probability are positive at the states `0 ≤ i < N`.
theorem fixation_lt_succ {i : ℕ} (hi : i < N) :
    fixation N a b c d w i < fixation N a b c d w (i + 1) := by
  have hrho := rho_pos (up_down_pos hN ha hb hc hd hw0 hw1) hi
  have hS := scale_pos_of_le hN ha hb hc hd hw0 hw1 (i := N) (by omega) le_rfl
  have := fixation_succ_sub (N := N) (a := a) (b := b) (c := c) (d := d) (w := w) i
  have : 0 < fixation N a b c d w (i + 1) - fixation N a b c d w i := by
    rw [this]; positivity
  linarith

-- The fixation probability solves the first-step equations at the interior states.
theorem fixation_harmonic (i : Fin (N + 1)) (hi0 : i ≠ 0) (hiN : i ≠ Fin.last N) :
    fixation N a b c d w i =
      ∑ j, gameMatrix N a b c d w i j * fixation N a b c d w j := by
  have hi0' : 0 < (i : ℕ) := Nat.pos_of_ne_zero fun h => hi0 (Fin.ext h)
  have hiN' : (i : ℕ) < N := lt_of_le_of_ne (Nat.lt_succ_iff.1 i.2) fun h => hiN (Fin.ext h)
  have hsum := sum_prob_mul (a := up N a b c d w) (b := down N a b c d w) i hi0' hiN'
    (fun n => fixation N a b c d w n)
  have hup := up_pos hN ha hb hc hd hw0 hw1 hi0' hiN'
  obtain ⟨p, hp⟩ : ∃ p, (i : ℕ) = p + 1 := ⟨(i : ℕ) - 1, by omega⟩
  -- the balance `α i (π (i+1) - π i) = β i (π i - π (i-1))`
  have hbal : up N a b c d w i * (fixation N a b c d w ((i : ℕ) + 1) - fixation N a b c d w i) =
      down N a b c d w i * (fixation N a b c d w i - fixation N a b c d w ((i : ℕ) - 1)) := by
    have h1 := fixation_succ_sub (N := N) (a := a) (b := b) (c := c) (d := d) (w := w) (i : ℕ)
    have h2 := fixation_succ_sub (N := N) (a := a) (b := b) (c := c) (d := d) (w := w) p
    rw [hp] at h1 ⊢
    rw [Nat.add_sub_cancel, h1, h2]
    have hrho : rho (up N a b c d w) (down N a b c d w) (p + 1) =
        rho (up N a b c d w) (down N a b c d w) p *
          (down N a b c d w (p + 1) / up N a b c d w (p + 1)) := rho_succ _ _ p
    rw [hrho, ← hp]
    field_simp
  change fixation N a b c d w (i : ℕ) = ∑ j, prob (up N a b c d w) (down N a b c d w) N i j *
    fixation N a b c d w (j : ℕ)
  rw [hsum]
  linarith [hbal]

-- **The fixation probability of the chain.** For `N ≥ 2` individuals, positive pay-offs and an
-- intensity of selection `w ∈ [0, 1]`, the probability that the chain `gameMatrix N a b c d w`
-- started at `i` individuals of type `A` is at the state `N` after `n` steps converges, as
-- `n → ∞`, to `fixation N a b c d w i`. Since the state `N` absorbs, that `n`-step probability is
-- the probability that `A` has fixed by time `n`, so its limit is the probability that `A` fixes
-- (Souza, Ferreira and Neves 2018, Section 2, Eqs. (10)–(12)).
theorem tendsto_pow_gameMatrix_last (i : Fin (N + 1)) :
    Tendsto (fun n => (gameMatrix N a b c d w ^ n) i (Fin.last N)) atTop
      (𝓝 (fixation N a b c d w i)) := by
  have hP := gameMatrix_mem_rowStochastic hN ha hb hc hd hw0 hw1
  have hzz := gameMatrix_last_last (N := N) (a := a) (b := b) (c := c) (d := d) (w := w)
  have hne : (0 : Fin (N + 1)) ≠ Fin.last N := by
    intro h
    have := congrArg Fin.val h
    simp at this
    omega
  have hlim := Matrix.limUnder_pow_apply_eq_of_harmonic hP (B := {0, Fin.last N})
    (by
      rintro x (rfl | rfl)
      · exact gameMatrix_zero_zero
      · exact hzz)
    (by
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hx
      obtain ⟨n, hn⟩ := exists_pow_pos_last hN ha hb hc hd hw0 hw1 x
        (Nat.pos_of_ne_zero fun h => hx.1 (Fin.ext h))
      exact ⟨n, Fin.last N, by simp, hn⟩)
    (z := Fin.last N) (by simp)
    (φ := fun j => fixation N a b c d w (j : ℕ))
    (by
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hx
      exact fixation_harmonic hN ha hb hc hd hw0 hw1 x hx.1 hx.2)
    (by simpa using fixation_last hN ha hb hc hd hw0 hw1)
    (by
      rintro x (rfl | rfl) hx
      · simpa using fixation_zero (N := N) (a := a) (b := b) (c := c) (d := d) (w := w)
      · exact absurd rfl hx) i
  have htend := Matrix.tendsto_pow_apply_of_absorbing hP hzz i
  rwa [hlim] at htend

end Chain

/-! ### The relative fitness crosses `1` at most once -/

-- The difference of the two fitnesses is an affine function of `i`.
theorem fitA_sub_fitB_eq (hN : 2 ≤ N) (i : ℕ) :
    fitA N a b w i - fitB N c d w i = (fitA N a b w 1 - fitB N c d w 1) +
      ((i : ℝ) - 1) * (w * (a - b - c + d) / ((N : ℝ) - 1)) := by
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hden : (N : ℝ) - 1 ≠ 0 := by intro h; linarith [h]
  unfold fitA fitB
  field_simp
  ring

-- The cast of `N - 1` to the reals.
theorem cast_pred (hN : 2 ≤ N) : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
  have : (1 : ℕ) ≤ N := by omega
  push_cast [Nat.cast_sub this]
  ring

-- If the fitness of `A` exceeds that of `B` at both `1` and `N - 1`, it does so at every
-- interior state: an affine function positive at both ends of an interval is positive on it.
theorem fitB_lt_fitA_of_ends (hN : 2 ≤ N) (h1 : fitB N c d w 1 < fitA N a b w 1)
    (h2 : fitB N c d w (N - 1) < fitA N a b w (N - 1)) {i : ℕ} (hi0 : 1 ≤ i) (hiN : i < N) :
    fitB N c d w i < fitA N a b w i := by
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast hi0
  have hiN' : (i : ℝ) ≤ (N : ℝ) - 1 := by
    have : i + 1 ≤ N := hiN
    have : ((i : ℝ)) + 1 ≤ N := by exact_mod_cast this
    linarith
  have hi := fitA_sub_fitB_eq (a := a) (b := b) (c := c) (d := d) (w := w) hN i
  have hend := fitA_sub_fitB_eq (a := a) (b := b) (c := c) (d := d) (w := w) hN (N - 1)
  rw [cast_pred hN] at hend
  set s : ℝ := w * (a - b - c + d) / ((N : ℝ) - 1) with hs
  rcases le_or_gt 0 s with hsp | hsn
  · nlinarith
  · nlinarith

-- The mirror statement: a fitness of `A` below that of `B` at both ends stays below.
theorem fitA_lt_fitB_of_ends (hN : 2 ≤ N) (h1 : fitA N a b w 1 < fitB N c d w 1)
    (h2 : fitA N a b w (N - 1) < fitB N c d w (N - 1)) {i : ℕ} (hi0 : 1 ≤ i) (hiN : i < N) :
    fitA N a b w i < fitB N c d w i := by
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast hi0
  have hiN' : (i : ℝ) ≤ (N : ℝ) - 1 := by
    have : i + 1 ≤ N := hiN
    have : ((i : ℝ)) + 1 ≤ N := by exact_mod_cast this
    linarith
  have hi := fitA_sub_fitB_eq (a := a) (b := b) (c := c) (d := d) (w := w) hN i
  have hend := fitA_sub_fitB_eq (a := a) (b := b) (c := c) (d := d) (w := w) hN (N - 1)
  rw [cast_pred hN] at hend
  set s : ℝ := w * (a - b - c + d) / ((N : ℝ) - 1) with hs
  rcases le_or_gt 0 s with hsp | hsn
  · nlinarith
  · nlinarith

-- With the fitness of `A` above that of `B` at `1` and below it at `N - 1`, the difference of
-- the two fitnesses strictly decreases over the interior states.
theorem fitA_sub_fitB_strictAnti (hN : 2 ≤ N) (h1 : fitB N c d w 1 < fitA N a b w 1)
    (h2 : fitA N a b w (N - 1) < fitB N c d w (N - 1)) {i j : ℕ} (hi0 : 1 ≤ i) (hij : i < j)
    (hjN : j < N) :
    fitA N a b w j - fitB N c d w j < fitA N a b w i - fitB N c d w i := by
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast hi0
  have hij' : (i : ℝ) < j := by exact_mod_cast hij
  have hjN' : (j : ℝ) ≤ (N : ℝ) - 1 := by
    have : j + 1 ≤ N := hjN
    have : ((j : ℝ)) + 1 ≤ N := by exact_mod_cast this
    linarith
  have hN3 : (3 : ℝ) ≤ N := by
    by_contra hcon
    push Not at hcon
    have : N = 2 := by
      have : (N : ℝ) < 3 := hcon
      have : N < 3 := by exact_mod_cast this
      omega
    subst this
    norm_num at h1 h2
    linarith
  have hi := fitA_sub_fitB_eq (a := a) (b := b) (c := c) (d := d) (w := w) hN i
  have hj := fitA_sub_fitB_eq (a := a) (b := b) (c := c) (d := d) (w := w) hN j
  have hend := fitA_sub_fitB_eq (a := a) (b := b) (c := c) (d := d) (w := w) hN (N - 1)
  rw [cast_pred hN] at hend
  set s : ℝ := w * (a - b - c + d) / ((N : ℝ) - 1) with hs
  have hsneg : s < 0 := by nlinarith
  nlinarith

-- The mirror statement for the coordination case.
theorem fitA_sub_fitB_strictMono (hN : 2 ≤ N) (h1 : fitA N a b w 1 < fitB N c d w 1)
    (h2 : fitB N c d w (N - 1) < fitA N a b w (N - 1)) {i j : ℕ} (hi0 : 1 ≤ i) (hij : i < j)
    (hjN : j < N) :
    fitA N a b w i - fitB N c d w i < fitA N a b w j - fitB N c d w j := by
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast hi0
  have hij' : (i : ℝ) < j := by exact_mod_cast hij
  have hjN' : (j : ℝ) ≤ (N : ℝ) - 1 := by
    have : j + 1 ≤ N := hjN
    have : ((j : ℝ)) + 1 ≤ N := by exact_mod_cast this
    linarith
  have hN3 : (3 : ℝ) ≤ N := by
    by_contra hcon
    push Not at hcon
    have : N = 2 := by
      have : (N : ℝ) < 3 := hcon
      have : N < 3 := by exact_mod_cast this
      omega
    subst this
    norm_num at h1 h2
    linarith
  have hi := fitA_sub_fitB_eq (a := a) (b := b) (c := c) (d := d) (w := w) hN i
  have hj := fitA_sub_fitB_eq (a := a) (b := b) (c := c) (d := d) (w := w) hN j
  have hend := fitA_sub_fitB_eq (a := a) (b := b) (c := c) (d := d) (w := w) hN (N - 1)
  rw [cast_pred hN] at hend
  set s : ℝ := w * (a - b - c + d) / ((N : ℝ) - 1) with hs
  have hspos : 0 < s := by nlinarith
  nlinarith

section Scenarios

variable (hN : 2 ≤ N) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (hw0 : 0 ≤ w)
  (hw1 : w ≤ 1)

include hN ha hb hc hd hw0 hw1

-- The relative fitness exceeds `1` exactly when the fitness of `A` exceeds that of `B`.
omit ha hb in
theorem one_lt_ratio_iff {i : ℕ} (hiN : i < N) :
    1 < ratio N a b c d w i ↔ fitB N c d w i < fitA N a b w i :=
  one_lt_div (fitB_pos hN hc hd hw0 hw1 hiN)

omit ha hb in
theorem ratio_lt_one_iff {i : ℕ} (hiN : i < N) :
    ratio N a b c d w i < 1 ↔ fitA N a b w i < fitB N c d w i :=
  div_lt_one (fitB_pos hN hc hd hw0 hw1 hiN)

omit ha hb in
theorem ratio_le_one_iff {i : ℕ} (hiN : i < N) :
    ratio N a b c d w i ≤ 1 ↔ fitA N a b w i ≤ fitB N c d w i :=
  div_le_one (fitB_pos hN hc hd hw0 hw1 hiN)

-- **Dominance of `A`.** If `r 1 > 1` and `r (N-1) > 1`, then `r i > 1` at every interior state.
omit ha hb in
theorem one_lt_ratio_of_ends (h1 : 1 < ratio N a b c d w 1)
    (h2 : 1 < ratio N a b c d w (N - 1)) {i : ℕ} (hi0 : 1 ≤ i) (hiN : i < N) :
    1 < ratio N a b c d w i := by
  rw [one_lt_ratio_iff hN hc hd hw0 hw1 hiN]
  exact fitB_lt_fitA_of_ends hN ((one_lt_ratio_iff hN hc hd hw0 hw1 (by omega)).1 h1)
    ((one_lt_ratio_iff hN hc hd hw0 hw1 (by omega)).1 h2) hi0 hiN

-- **Dominance of `B`.** If `r 1 < 1` and `r (N-1) < 1`, then `r i < 1` at every interior state.
omit ha hb in
theorem ratio_lt_one_of_ends (h1 : ratio N a b c d w 1 < 1)
    (h2 : ratio N a b c d w (N - 1) < 1) {i : ℕ} (hi0 : 1 ≤ i) (hiN : i < N) :
    ratio N a b c d w i < 1 := by
  rw [ratio_lt_one_iff hN hc hd hw0 hw1 hiN]
  exact fitA_lt_fitB_of_ends hN ((ratio_lt_one_iff hN hc hd hw0 hw1 (by omega)).1 h1)
    ((ratio_lt_one_iff hN hc hd hw0 hw1 (by omega)).1 h2) hi0 hiN

-- **Coexistence.** If `r 1 > 1 > r (N-1)`, there is a least interior state `m` with `r m ≤ 1`;
-- before it `r > 1` and after it `r < 1`.
omit ha hb in
theorem exists_pivot_coexistence (h1 : 1 < ratio N a b c d w 1)
    (h2 : ratio N a b c d w (N - 1) < 1) :
    ∃ m, 1 ≤ m ∧ m < N ∧ (∀ i, 1 ≤ i → i < m → 1 < ratio N a b c d w i) ∧
      ratio N a b c d w m ≤ 1 ∧ ∀ i, m < i → i < N → ratio N a b c d w i < 1 := by
  classical
  have hex : ∃ i, 1 ≤ i ∧ i < N ∧ ratio N a b c d w i ≤ 1 :=
    ⟨N - 1, by omega, by omega, h2.le⟩
  set m := Nat.find hex with hm
  obtain ⟨hm1, hmN, hmr⟩ := Nat.find_spec hex
  refine ⟨m, hm1, hmN, fun i hi0 him => ?_, hmr, fun i hmi hiN => ?_⟩
  · by_contra hcon
    push Not at hcon
    exact Nat.find_min hex him ⟨hi0, by omega, hcon⟩
  · rw [ratio_lt_one_iff hN hc hd hw0 hw1 hiN]
    have hstrict := fitA_sub_fitB_strictAnti (a := a) (b := b) (c := c) (d := d) (w := w) hN
      ((one_lt_ratio_iff hN hc hd hw0 hw1 (by omega)).1 h1)
      ((ratio_lt_one_iff hN hc hd hw0 hw1 (by omega)).1 h2) hm1 hmi hiN
    have hle := (ratio_le_one_iff hN hc hd hw0 hw1 hmN).1 hmr
    linarith

-- **Coordination.** If `r 1 < 1 < r (N-1)`, there is a least interior state `m` with `r m ≥ 1`;
-- before it `r < 1` and after it `r > 1`.
omit ha hb in
theorem exists_pivot_coordination (h1 : ratio N a b c d w 1 < 1)
    (h2 : 1 < ratio N a b c d w (N - 1)) :
    ∃ m, 1 ≤ m ∧ m < N ∧ (∀ i, 1 ≤ i → i < m → ratio N a b c d w i < 1) ∧
      1 ≤ ratio N a b c d w m ∧ ∀ i, m < i → i < N → 1 < ratio N a b c d w i := by
  classical
  have hex : ∃ i, 1 ≤ i ∧ i < N ∧ 1 ≤ ratio N a b c d w i :=
    ⟨N - 1, by omega, by omega, h2.le⟩
  set m := Nat.find hex with hm
  obtain ⟨hm1, hmN, hmr⟩ := Nat.find_spec hex
  refine ⟨m, hm1, hmN, fun i hi0 him => ?_, hmr, fun i hmi hiN => ?_⟩
  · by_contra hcon
    push Not at hcon
    exact Nat.find_min hex him ⟨hi0, by omega, hcon⟩
  · rw [one_lt_ratio_iff hN hc hd hw0 hw1 hiN]
    have hstrict := fitA_sub_fitB_strictMono (a := a) (b := b) (c := c) (d := d) (w := w) hN
      ((ratio_lt_one_iff hN hc hd hw0 hw1 (by omega)).1 h1)
      ((one_lt_ratio_iff hN hc hd hw0 hw1 (by omega)).1 h2) hm1 hmi hiN
    have hge' : fitB N c d w m ≤ fitA N a b w m := by
      by_contra hcon
      push Not at hcon
      exact absurd ((ratio_lt_one_iff hN hc hd hw0 hw1 hmN).2 hcon) (not_lt.2 hmr)
    linarith

/-! ### The increments of the fixation probability -/

-- The recursion `d (i+1) = r i⁻¹ d i` of the increments of the fixation probability.
theorem increment_succ {i : ℕ} (hi0 : 0 < i) (hiN : i < N) :
    fixation N a b c d w (i + 1) - fixation N a b c d w i =
      (ratio N a b c d w i)⁻¹ * (fixation N a b c d w i - fixation N a b c d w (i - 1)) := by
  obtain ⟨q, hq⟩ : ∃ q, i = q + 1 := ⟨i - 1, by omega⟩
  have h1 := fixation_succ_sub (N := N) (a := a) (b := b) (c := c) (d := d) (w := w) i
  have h2 := fixation_succ_sub (N := N) (a := a) (b := b) (c := c) (d := d) (w := w) q
  have hrho : rho (up N a b c d w) (down N a b c d w) (q + 1) =
      rho (up N a b c d w) (down N a b c d w) q *
        (down N a b c d w (q + 1) / up N a b c d w (q + 1)) := rho_succ _ _ q
  rw [hq] at h1 ⊢
  rw [Nat.add_sub_cancel, h1, h2, hrho, ← hq,
    down_div_up hN ha hb hc hd hw0 hw1 hi0 hiN]
  ring

-- Where `r i > 1` the increments decrease, where `r i < 1` they increase, and where `r i ≤ 1`
-- they do not decrease.
theorem increment_lt_of_one_lt_ratio {i : ℕ} (hi0 : 0 < i) (hiN : i < N)
    (hr : 1 < ratio N a b c d w i) :
    fixation N a b c d w (i + 1) - fixation N a b c d w i <
      fixation N a b c d w i - fixation N a b c d w (i - 1) := by
  have hdpos : 0 < fixation N a b c d w i - fixation N a b c d w (i - 1) := by
    have := fixation_lt_succ hN ha hb hc hd hw0 hw1 (i := i - 1) (by omega)
    rw [show i - 1 + 1 = i by omega] at this
    linarith
  rw [increment_succ hN ha hb hc hd hw0 hw1 hi0 hiN]
  have hinv : (ratio N a b c d w i)⁻¹ < 1 := by
    rw [inv_lt_one_iff₀]
    right
    exact hr
  nlinarith

theorem lt_increment_of_ratio_lt_one {i : ℕ} (hi0 : 0 < i) (hiN : i < N)
    (hr : ratio N a b c d w i < 1) :
    fixation N a b c d w i - fixation N a b c d w (i - 1) <
      fixation N a b c d w (i + 1) - fixation N a b c d w i := by
  have hdpos : 0 < fixation N a b c d w i - fixation N a b c d w (i - 1) := by
    have := fixation_lt_succ hN ha hb hc hd hw0 hw1 (i := i - 1) (by omega)
    rw [show i - 1 + 1 = i by omega] at this
    linarith
  have hrpos : 0 < ratio N a b c d w i := by
    unfold ratio
    exact div_pos (fitA_pos hN ha hb hw0 hw1 hi0 hiN.le) (fitB_pos hN hc hd hw0 hw1 hiN)
  rw [increment_succ hN ha hb hc hd hw0 hw1 hi0 hiN]
  have hinv : 1 < (ratio N a b c d w i)⁻¹ := by
    rw [one_lt_inv_iff₀]
    exact ⟨hrpos, hr⟩
  nlinarith

theorem le_increment_of_ratio_le_one {i : ℕ} (hi0 : 0 < i) (hiN : i < N)
    (hr : ratio N a b c d w i ≤ 1) :
    fixation N a b c d w i - fixation N a b c d w (i - 1) ≤
      fixation N a b c d w (i + 1) - fixation N a b c d w i := by
  rcases lt_or_eq_of_le hr with hlt | heq
  · exact (lt_increment_of_ratio_lt_one hN ha hb hc hd hw0 hw1 hi0 hiN hlt).le
  · have hdpos : 0 < fixation N a b c d w i - fixation N a b c d w (i - 1) := by
      have := fixation_lt_succ hN ha hb hc hd hw0 hw1 (i := i - 1) (by omega)
      rw [show i - 1 + 1 = i by omega] at this
      linarith
    rw [increment_succ hN ha hb hc hd hw0 hw1 hi0 hiN, heq]
    simp

theorem increment_le_of_one_le_ratio {i : ℕ} (hi0 : 0 < i) (hiN : i < N)
    (hr : 1 ≤ ratio N a b c d w i) :
    fixation N a b c d w (i + 1) - fixation N a b c d w i ≤
      fixation N a b c d w i - fixation N a b c d w (i - 1) := by
  rcases lt_or_eq_of_le hr with hlt | heq
  · exact (increment_lt_of_one_lt_ratio hN ha hb hc hd hw0 hw1 hi0 hiN hlt).le
  · have hdpos : 0 < fixation N a b c d w i - fixation N a b c d w (i - 1) := by
      have := fixation_lt_succ hN ha hb hc hd hw0 hw1 (i := i - 1) (by omega)
      rw [show i - 1 + 1 = i by omega] at this
      linarith
    rw [increment_succ hN ha hb hc hd hw0 hw1 hi0 hiN, ← heq]
    simp

/-! ### The closed form, the neutral case and frequency-independent fitness -/

-- The increments `ρ k` of the scale function are the products `∏_{m=1}^{k} r m⁻¹`.
theorem rho_eq_prod {k : ℕ} (hk : k < N) :
    rho (up N a b c d w) (down N a b c d w) k =
      ∏ m ∈ Finset.Icc 1 k, (ratio N a b c d w m)⁻¹ := by
  induction k with
  | zero => simp [rho_zero]
  | succ k ih =>
    rw [rho_succ, ih (by omega), Finset.prod_Icc_succ_top (by omega),
      down_div_up hN ha hb hc hd hw0 hw1 (by omega) hk]

-- The scale function at `N`: `S N = 1 + ∑_{j=1}^{N-1} ∏_{k=1}^{j} r k⁻¹`.
theorem scale_eq_sum_prod :
    scale (up N a b c d w) (down N a b c d w) N =
      1 + ∑ j ∈ Finset.Icc 1 (N - 1), ∏ k ∈ Finset.Icc 1 j, (ratio N a b c d w k)⁻¹ := by
  have hIcc : Finset.Icc 1 (N - 1) = Finset.Ico 1 N := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  unfold scale
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega), rho_zero, hIcc]
  congr 1
  exact Finset.sum_congr rfl fun j hj => rho_eq_prod hN ha hb hc hd hw0 hw1
    (by simp only [Finset.mem_Ico] at hj; omega)

-- The fixation probability of a single `A` individual, `ρ_A = π 1`.
theorem fixation_one_eq :
    fixation N a b c d w 1 =
      (1 + ∑ j ∈ Finset.Icc 1 (N - 1), ∏ k ∈ Finset.Icc 1 j, (ratio N a b c d w k)⁻¹)⁻¹ := by
  rw [← scale_eq_sum_prod hN ha hb hc hd hw0 hw1]
  unfold fixation
  rw [scale_one, inv_eq_one_div]

-- In the neutral case `w = 0` every relative fitness is `1`.
omit hN ha hb hc hd hw0 hw1 in
theorem ratio_eq_one_of_neutral (hw : w = 0) {i : ℕ} : ratio N a b c d w i = 1 := by
  subst hw
  simp [ratio, fitA, fitB]

-- In the neutral case the fixation probability is `i / N`.
theorem fixation_eq_of_neutral (hw : w = 0) {i : ℕ} (hi : i ≤ N) :
    fixation N a b c d w i = (i : ℝ) / N := by
  have hrho : ∀ k, k < N → rho (up N a b c d w) (down N a b c d w) k = 1 := by
    intro k hk
    rw [rho_eq_prod hN ha hb hc hd hw0 hw1 hk]
    exact Finset.prod_eq_one fun m _ => by
      rw [ratio_eq_one_of_neutral (N := N) (a := a) (b := b) (c := c) (d := d) hw]; norm_num
  have hscale : ∀ j, j ≤ N → scale (up N a b c d w) (down N a b c d w) j = (j : ℝ) := by
    intro j hj
    unfold scale
    rw [Finset.sum_congr rfl fun k hk => hrho k (by simp only [Finset.mem_range] at hk; omega)]
    simp
  unfold fixation
  rw [hscale i hi, hscale N le_rfl]

-- With frequency-independent fitness (`a = b` and `c = d`) every relative fitness is the same.
omit ha hc hw0 hw1 in
theorem ratio_eq_of_freqIndep (hab : a = b) (hcd : c = d) (i : ℕ) :
    ratio N a b c d w i = ratio N a b c d w 1 := by
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hden : (N : ℝ) - 1 ≠ 0 := by intro h; linarith [h]
  have hfA : fitA N a b w i = fitA N a b w 1 := by
    unfold fitA
    subst hab
    field_simp
    ring
  have hfB : fitB N c d w i = fitB N c d w 1 := by
    unfold fitB
    subst hcd
    field_simp
    ring
  unfold ratio
  rw [hfA, hfB]

-- **Frequency-independent fitness.** When `a = b` and `c = d` the fitnesses do not depend on the
-- number of `A` individuals, so every relative fitness equals `r = r 1`, and for `r ≠ 1` the
-- fixation probability of a single `A` individual is the fixation probability
-- `(1 - r⁻¹) / (1 - r⁻¹ ^ N)` of a single mutant of relative fitness `r` in the Moran process
-- with constant fitness (Souza, Ferreira and Neves 2018, Section 2, which recovers the
-- frequency-independent Moran process of Population Genetics by taking `a = b` and `c = d`).
theorem fixation_one_eq_moranFixation (hab : a = b) (hcd : c = d)
    (hr : ratio N a b c d w 1 ≠ 1) :
    fixation N a b c d w 1 =
      WantedExt.Biology.Ecology.IsothermalTheoremWanted.moranFixation
        (ratio N a b c d w 1) N := by
  have hrho : ∀ k, k < N → rho (up N a b c d w) (down N a b c d w) k =
      (ratio N a b c d w 1)⁻¹ ^ k := by
    intro k hk
    rw [rho_eq_prod hN ha hb hc hd hw0 hw1 hk,
      Finset.prod_congr rfl fun m hm => by
        simp only [Finset.mem_Icc] at hm
        rw [ratio_eq_of_freqIndep hN hb hd hab hcd m],
      Finset.prod_const, Nat.card_Icc]
    congr 1
  have hscale : scale (up N a b c d w) (down N a b c d w) N =
      (1 - (ratio N a b c d w 1)⁻¹ ^ N) / (1 - (ratio N a b c d w 1)⁻¹) := by
    unfold scale
    rw [Finset.sum_congr rfl fun k hk => hrho k (by simp only [Finset.mem_range] at hk; omega)]
    have hinv : (ratio N a b c d w 1)⁻¹ ≠ 1 := by
      rw [Ne, inv_eq_one]
      exact hr
    rw [geom_sum_eq hinv, ← neg_div_neg_eq]
    congr 1 <;> ring
  unfold fixation WantedExt.Biology.Ecology.IsothermalTheoremWanted.moranFixation
  rw [scale_one, hscale, one_div, inv_div]

/-! ### The shape of the graph in each evolutionary scenario -/

-- In the dominance scenario `B ←← A` the increments strictly increase: the graph is convex.
theorem increments_strictMono_of_dominance_B (h1 : ratio N a b c d w 1 < 1)
    (h2 : ratio N a b c d w (N - 1) < 1) {j k : ℕ} (hjk : j < k) (hk : k < N) :
    fixation N a b c d w (j + 1) - fixation N a b c d w j <
      fixation N a b c d w (k + 1) - fixation N a b c d w k := by
  have step : ∀ l, l + 1 < N → fixation N a b c d w (l + 1) - fixation N a b c d w l <
      fixation N a b c d w (l + 2) - fixation N a b c d w (l + 1) := by
    intro l hl
    have := lt_increment_of_ratio_lt_one hN ha hb hc hd hw0 hw1 (i := l + 1) (by omega) hl
      (ratio_lt_one_of_ends hN hc hd hw0 hw1 h1 h2 (by omega) hl)
    simpa using this
  calc fixation N a b c d w (j + 1) - fixation N a b c d w j
      < fixation N a b c d w (j + 2) - fixation N a b c d w (j + 1) := step j (by omega)
    _ ≤ fixation N a b c d w (k + 1) - fixation N a b c d w k :=
        MathlibExt.Order.SequenceChord.increments_le_of_step_le
          (π := fun n => fixation N a b c d w n) (lo := 0) (N := N)
          (fun l _ hl => (step l hl).le) (Nat.zero_le _) (by omega) hk

-- In the dominance scenario `B →→ A` the increments strictly decrease: the graph is concave.
theorem increments_strictAnti_of_dominance_A (h1 : 1 < ratio N a b c d w 1)
    (h2 : 1 < ratio N a b c d w (N - 1)) {j k : ℕ} (hjk : j < k) (hk : k < N) :
    fixation N a b c d w (k + 1) - fixation N a b c d w k <
      fixation N a b c d w (j + 1) - fixation N a b c d w j := by
  have step : ∀ l, l + 1 < N → fixation N a b c d w (l + 2) - fixation N a b c d w (l + 1) <
      fixation N a b c d w (l + 1) - fixation N a b c d w l := by
    intro l hl
    have := increment_lt_of_one_lt_ratio hN ha hb hc hd hw0 hw1 (i := l + 1) (by omega) hl
      (one_lt_ratio_of_ends hN hc hd hw0 hw1 h1 h2 (by omega) hl)
    simpa using this
  calc fixation N a b c d w (k + 1) - fixation N a b c d w k
      ≤ fixation N a b c d w (j + 2) - fixation N a b c d w (j + 1) :=
        MathlibExt.Order.SequenceChord.increments_le_of_step_ge
          (π := fun n => fixation N a b c d w n) (lo := 0) (hi := N - 1)
          (fun l _ hl => (step l (by omega)).le) (Nat.zero_le _) (by omega) (by omega)
    _ < fixation N a b c d w (j + 1) - fixation N a b c d w j := step j (by omega)

-- The increments of the fixation probability in terms of its values.
omit hN ha hb hc hd hw0 hw1 in
theorem increment_eq (i : ℕ) :
    increment N a b c d w i = fixation N a b c d w i - fixation N a b c d w (i - 1) := rfl

omit hN ha hb hc hd hw0 hw1 in
theorem increment_succ_eq (i : ℕ) :
    increment N a b c d w (i + 1) = fixation N a b c d w (i + 1) - fixation N a b c d w i := rfl

-- In the dominance scenario `B ←← A` the graph lies strictly below the neutral line `i / N`.
theorem fixation_lt_div_of_dominance_B (h1 : ratio N a b c d w 1 < 1)
    (h2 : ratio N a b c d w (N - 1) < 1) {i : ℕ} (hi0 : 1 ≤ i) (hiN : i < N) :
    fixation N a b c d w i < (i : ℝ) / N := by
  have hNpos : (0 : ℝ) < N := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hchord := MathlibExt.Order.SequenceChord.mul_lt_mul_of_increments_strictMono
    (π := fun n => fixation N a b c d w n) (N := N) fixation_zero
    (fun j k hjk hk => increments_strictMono_of_dominance_B hN ha hb hc hd hw0 hw1 h1 h2 hjk hk)
    hi0 hiN
  rw [fixation_last hN ha hb hc hd hw0 hw1, mul_one] at hchord
  rw [lt_div_iff₀ hNpos]
  linarith

-- In the dominance scenario `B →→ A` the graph lies strictly above the neutral line `i / N`.
theorem div_lt_fixation_of_dominance_A (h1 : 1 < ratio N a b c d w 1)
    (h2 : 1 < ratio N a b c d w (N - 1)) {i : ℕ} (hi0 : 1 ≤ i) (hiN : i < N) :
    (i : ℝ) / N < fixation N a b c d w i := by
  have hNpos : (0 : ℝ) < N := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hchord := MathlibExt.Order.SequenceChord.mul_lt_mul_of_increments_strictAnti
    (π := fun n => fixation N a b c d w n) (N := N) fixation_zero
    (fun j k hjk hk => increments_strictAnti_of_dominance_A hN ha hb hc hd hw0 hw1 h1 h2 hjk hk)
    hi0 hiN
  rw [fixation_last hN ha hb hc hd hw0 hw1, mul_one] at hchord
  rw [div_lt_iff₀ hNpos]
  linarith

-- In the coexistence case the increments first decrease and then increase: they form a valley
-- with pivot `m - 1`, where `m` is the first interior state with `r m ≤ 1`.
theorem increments_valley_of_coexistence {m : ℕ} (hm1 : 1 ≤ m) (hmN : m < N)
    (hlt : ∀ i, 1 ≤ i → i < m → 1 < ratio N a b c d w i) (hle : ratio N a b c d w m ≤ 1)
    (hgt : ∀ i, m < i → i < N → ratio N a b c d w i < 1) :
    (∀ p q, p ≤ q → q ≤ m - 1 → fixation N a b c d w (q + 1) - fixation N a b c d w q ≤
        fixation N a b c d w (p + 1) - fixation N a b c d w p) ∧
      (∀ p q, m - 1 ≤ p → p ≤ q → q < N → fixation N a b c d w (p + 1) - fixation N a b c d w p ≤
        fixation N a b c d w (q + 1) - fixation N a b c d w q) := by
  constructor
  · refine fun p q hpq hq => MathlibExt.Order.SequenceChord.increments_le_of_step_ge
      (π := fun n => fixation N a b c d w n) (lo := 0) (hi := m - 1) (fun l _ hl => ?_)
      (Nat.zero_le _) hpq hq
    have := increment_lt_of_one_lt_ratio hN ha hb hc hd hw0 hw1 (i := l + 1) (by omega)
      (by omega) (hlt (l + 1) (by omega) (by omega))
    simpa using this.le
  · refine fun p q hmp hpq hq => MathlibExt.Order.SequenceChord.increments_le_of_step_le
      (π := fun n => fixation N a b c d w n) (lo := m - 1) (N := N) (fun l hl hlN => ?_)
      hmp hpq hq
    have hr : ratio N a b c d w (l + 1) ≤ 1 := by
      rcases Nat.lt_or_ge m (l + 1) with hml | hml
      · exact (hgt (l + 1) hml (by omega)).le
      · have : l + 1 = m := by omega
        rw [this]
        exact hle
    have := le_increment_of_ratio_le_one hN ha hb hc hd hw0 hw1 (i := l + 1) (by omega)
      (by omega) hr
    simpa using this

-- In the coordination case the increments first increase and then decrease: they form a hill
-- with pivot `m - 1`, where `m` is the first interior state with `r m ≥ 1`.
theorem increments_hill_of_coordination {m : ℕ} (hm1 : 1 ≤ m) (hmN : m < N)
    (hlt : ∀ i, 1 ≤ i → i < m → ratio N a b c d w i < 1) (hle : 1 ≤ ratio N a b c d w m)
    (hgt : ∀ i, m < i → i < N → 1 < ratio N a b c d w i) :
    (∀ p q, p ≤ q → q ≤ m - 1 → fixation N a b c d w (p + 1) - fixation N a b c d w p ≤
        fixation N a b c d w (q + 1) - fixation N a b c d w q) ∧
      (∀ p q, m - 1 ≤ p → p ≤ q → q < N → fixation N a b c d w (q + 1) - fixation N a b c d w q ≤
        fixation N a b c d w (p + 1) - fixation N a b c d w p) := by
  constructor
  · refine fun p q hpq hq => MathlibExt.Order.SequenceChord.increments_le_of_step_le
      (π := fun n => fixation N a b c d w n) (lo := 0) (N := m) (fun l _ hl => ?_)
      (Nat.zero_le _) hpq (by omega)
    have := lt_increment_of_ratio_lt_one hN ha hb hc hd hw0 hw1 (i := l + 1) (by omega)
      (by omega) (hlt (l + 1) (by omega) (by omega))
    simpa using this.le
  · refine fun p q hmp hpq hq => MathlibExt.Order.SequenceChord.increments_le_of_step_ge
      (π := fun n => fixation N a b c d w n) (lo := m - 1) (hi := N - 1) (fun l hl hlN => ?_)
      hmp hpq (by omega)
    have hr : 1 ≤ ratio N a b c d w (l + 1) := by
      rcases Nat.lt_or_ge m (l + 1) with hml | hml
      · exact (hgt (l + 1) hml (by omega)).le
      · have hlm : l + 1 = m := by omega
        rw [hlm]
        exact hle
    have := increment_le_of_one_le_ratio hN ha hb hc hd hw0 hw1 (i := l + 1) (by omega)
      (by omega) hr
    simpa using this

-- The neutral line crossed at most once, downwards, in the coexistence case.
theorem fixation_lt_div_of_coexistence (h1 : 1 < ratio N a b c d w 1)
    (h2 : ratio N a b c d w (N - 1) < 1) {j k : ℕ} (hj : 1 ≤ j) (hjk : j ≤ k) (hk : k < N)
    (hlt : fixation N a b c d w j < (j : ℝ) / N) : fixation N a b c d w k < (k : ℝ) / N := by
  have hNpos : (0 : ℝ) < N := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  obtain ⟨m, hm1, hmN, hmlt, hmle, hmgt⟩ :=
    exists_pivot_coexistence hN hc hd hw0 hw1 h1 h2
  obtain ⟨hdec, hinc⟩ :=
    increments_valley_of_coexistence hN ha hb hc hd hw0 hw1 hm1 hmN hmlt hmle hmgt
  have hlast := fixation_last hN ha hb hc hd hw0 hw1
  have hstart : (N : ℝ) * fixation N a b c d w j < j * fixation N a b c d w N := by
    rw [hlast, mul_one]
    rw [lt_div_iff₀ hNpos] at hlt
    linarith
  have := MathlibExt.Order.SequenceChord.mul_lt_mul_of_increments_valley
    (π := fun n => fixation N a b c d w n) (N := N) (m := m - 1) fixation_zero hdec hinc
    hj hjk hk hstart
  rw [hlast, mul_one] at this
  rw [lt_div_iff₀ hNpos]
  linarith

theorem fixation_le_div_of_coexistence (h1 : 1 < ratio N a b c d w 1)
    (h2 : ratio N a b c d w (N - 1) < 1) {j k : ℕ} (hj : 1 ≤ j) (hjk : j ≤ k) (hk : k < N)
    (hle : fixation N a b c d w j ≤ (j : ℝ) / N) : fixation N a b c d w k ≤ (k : ℝ) / N := by
  have hNpos : (0 : ℝ) < N := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  obtain ⟨m, hm1, hmN, hmlt, hmle, hmgt⟩ :=
    exists_pivot_coexistence hN hc hd hw0 hw1 h1 h2
  obtain ⟨hdec, hinc⟩ :=
    increments_valley_of_coexistence hN ha hb hc hd hw0 hw1 hm1 hmN hmlt hmle hmgt
  have hlast := fixation_last hN ha hb hc hd hw0 hw1
  have hstart : (N : ℝ) * fixation N a b c d w j ≤ j * fixation N a b c d w N := by
    rw [hlast, mul_one]
    rw [le_div_iff₀ hNpos] at hle
    linarith
  have := MathlibExt.Order.SequenceChord.mul_le_mul_of_increments_valley
    (π := fun n => fixation N a b c d w n) (N := N) (m := m - 1) fixation_zero hdec hinc
    hj hjk hk hstart
  rw [hlast, mul_one] at this
  rw [le_div_iff₀ hNpos]
  linarith

-- The neutral line crossed at most once, upwards, in the coordination case.
theorem div_lt_fixation_of_coordination (h1 : ratio N a b c d w 1 < 1)
    (h2 : 1 < ratio N a b c d w (N - 1)) {j k : ℕ} (hj : 1 ≤ j) (hjk : j ≤ k) (hk : k < N)
    (hlt : (j : ℝ) / N < fixation N a b c d w j) : (k : ℝ) / N < fixation N a b c d w k := by
  have hNpos : (0 : ℝ) < N := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  obtain ⟨m, hm1, hmN, hmlt, hmle, hmgt⟩ :=
    exists_pivot_coordination hN hc hd hw0 hw1 h1 h2
  obtain ⟨hinc, hdec⟩ :=
    increments_hill_of_coordination hN ha hb hc hd hw0 hw1 hm1 hmN hmlt hmle hmgt
  have hlast := fixation_last hN ha hb hc hd hw0 hw1
  have hstart : (j : ℝ) * fixation N a b c d w N < N * fixation N a b c d w j := by
    rw [hlast, mul_one]
    rw [div_lt_iff₀ hNpos] at hlt
    linarith
  have := MathlibExt.Order.SequenceChord.mul_lt_mul_of_increments_hill
    (π := fun n => fixation N a b c d w n) (N := N) (m := m - 1) fixation_zero hinc hdec
    hj hjk hk hstart
  rw [hlast, mul_one] at this
  rw [div_lt_iff₀ hNpos]
  linarith

theorem div_le_fixation_of_coordination (h1 : ratio N a b c d w 1 < 1)
    (h2 : 1 < ratio N a b c d w (N - 1)) {j k : ℕ} (hj : 1 ≤ j) (hjk : j ≤ k) (hk : k < N)
    (hle : (j : ℝ) / N ≤ fixation N a b c d w j) : (k : ℝ) / N ≤ fixation N a b c d w k := by
  have hNpos : (0 : ℝ) < N := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  obtain ⟨m, hm1, hmN, hmlt, hmle, hmgt⟩ :=
    exists_pivot_coordination hN hc hd hw0 hw1 h1 h2
  obtain ⟨hinc, hdec⟩ :=
    increments_hill_of_coordination hN ha hb hc hd hw0 hw1 hm1 hmN hmlt hmle hmgt
  have hlast := fixation_last hN ha hb hc hd hw0 hw1
  have hstart : (j : ℝ) * fixation N a b c d w N ≤ N * fixation N a b c d w j := by
    rw [hlast, mul_one]
    rw [div_le_iff₀ hNpos] at hle
    linarith
  have := MathlibExt.Order.SequenceChord.mul_le_mul_of_increments_hill
    (π := fun n => fixation N a b c d w n) (N := N) (m := m - 1) fixation_zero hinc hdec
    hj hjk hk hstart
  rw [hlast, mul_one] at this
  rw [div_le_iff₀ hNpos]
  linarith

/-! ### The theorem -/

/-- **Fixation probability of the two-strategy Moran game and its graph shapes.**
A population of `N ≥ 2` individuals of types `A` and `B` plays the game with
positive pay-off matrix `!![a, b; c, d]` at intensity of selection `w ∈ [0, 1]`. Write `r` for
the relative fitness `ratio N a b c d w`, `π` for `fixation N a b c d w`, `dπ` for its increments
`increment N a b c d w`, and `ρ_A = π 1`, `ρ_B = 1 - π (N-1)` for the fixation probabilities of
single mutants, whose neutral value is `1 / N`. Then, in the order of the conjuncts:

1. `π i` is the probability that `A` fixes from `i` individuals: the probability that the chain
   `gameMatrix N a b c d w` started at `i` is at the state `N` after `n` steps converges to
   `π i`; moreover `π 0 = 0`, `π N = 1`, and `dπ (i+1) = r i⁻¹ dπ i` for `1 ≤ i < N`.
2. `ρ_A = (1 + ∑_{j=1}^{N-1} ∏_{k=1}^{j} r k⁻¹)⁻¹`.
3. In the neutral case `w = 0`, `π i = i / N` for every `i ≤ N`.
4. With frequency-independent fitness, `a = b` and `c = d`, and `r 1 ≠ 1`, `ρ_A` is the fixation
   probability `(1 - r 1⁻¹) / (1 - r 1⁻¹ ^ N)` of a single mutant of relative fitness `r 1` in
   the Moran process with constant fitness.
5. Of the sixteen combinations of the signs of `r 1 - 1`, `r (N-1) - 1`, `ρ_A - 1/N` and
   `ρ_B - 1/N` only eight occur: `r 1 > 1` with `r (N-1) > 1` forces `ρ_A > 1/N` and
   `ρ_B < 1/N`; `r 1 < 1` with `r (N-1) < 1` forces `ρ_A < 1/N` and `ρ_B > 1/N`; `r 1 > 1` with
   `r (N-1) < 1` excludes `ρ_A < 1/N` together with `ρ_B < 1/N`; and `r 1 < 1` with
   `r (N-1) > 1` excludes `ρ_A > 1/N` together with `ρ_B > 1/N`. So when none of the four
   quantities is at its threshold, the signs are one of the eight combinations listed in the
   last conjunct of this item: the two dominance scenarios, the three with `r 1 > 1 > r (N-1)`
   and the three with `r 1 < 1 < r (N-1)`.
6. In the dominance scenarios, `π i < i / N` for `1 ≤ i < N` and `dπ` increases when `r 1 < 1`
   and `r (N-1) < 1` (a convex graph), and `π i > i / N` with `dπ` decreasing when `r 1 > 1` and
   `r (N-1) > 1` (a concave graph).
7. If `r 1 > 1 > r (N-1)` (the coexistence scenarios) there is exactly one `i*` with
   `1 ≤ i* < N`, `dπ (i+1) < dπ i` for `i < i*`, `dπ i < dπ (i+1)` for `i* < i < N` and
   `dπ i* ≤ dπ (i*+1)`: the graph is concave and then convex. With `ρ_A > 1/N` and
   `ρ_B > 1/N` there is moreover exactly one `ī` with `2 ≤ ī < N`, `π i ≥ i / N` for `i < ī` and
   `π i < i / N` for `ī ≤ i < N`; with `ρ_A > 1/N` and `ρ_B < 1/N`, `π i > i / N` throughout,
   and with `ρ_A < 1/N` and `ρ_B > 1/N`, `π i < i / N` throughout.
8. If `r 1 < 1 < r (N-1)` (the coordination scenarios) the mirror statements hold: exactly one
   `i*` with `dπ i < dπ (i+1)` for `i < i*`, `dπ (i+1) < dπ i` for `i* < i < N` and
   `dπ (i*+1) ≤ dπ i*`; with `ρ_A < 1/N` and `ρ_B < 1/N` exactly one `ī` with `2 ≤ ī < N`,
   `π i ≤ i / N` for `i < ī` and `π i > i / N` for `ī ≤ i < N`; with `ρ_A > 1/N` and
   `ρ_B < 1/N`, `π i > i / N` throughout, and with `ρ_A < 1/N` and `ρ_B > 1/N`, `π i < i / N`
   throughout.
9. Without its last condition the inflection point need not be unique: if `dπ (i+1) < dπ i` for
   `i ≤ j` and `dπ i < dπ (i+1)` for `i > j`, both `j` and `j + 1` satisfy the first two
   conditions of item 7.

Source: E. P. Souza, E. M. Ferreira and A. G. M. Neves, "Fixation probabilities for the Moran
process in evolutionary games with two strategies: graph shapes and large population
asymptotics", arXiv:1805.00117 (2018), Section 2 (the model, the recursion, Eqs. (11)–(13) and
Theorem 1, which is Theorem 1 of C. Taylor, D. Fudenberg, A. Sasaki and M. A. Nowak, "Evolutionary
game dynamics in finite populations", Bull. Math. Biol. 66 (2004), 1621–1644) and Section 3
(Propositions 1–4), with Appendix A for the proofs; the range of `ī` is `{2, …, N-1}`, where the
source prints `{2, …, N-2}`. -/
theorem moranGame_fixation_graph_shapes :
    (∀ i : Fin (N + 1), Tendsto (fun n => (gameMatrix N a b c d w ^ n) i (Fin.last N)) atTop
        (𝓝 (fixation N a b c d w i))) ∧
      fixation N a b c d w 0 = 0 ∧ fixation N a b c d w N = 1 ∧
      (∀ i, 1 ≤ i → i < N →
        increment N a b c d w (i + 1) = (ratio N a b c d w i)⁻¹ * increment N a b c d w i) ∧
    fixation N a b c d w 1 =
      (1 + ∑ j ∈ Finset.Icc 1 (N - 1), ∏ k ∈ Finset.Icc 1 j, (ratio N a b c d w k)⁻¹)⁻¹ ∧
    (w = 0 → ∀ i, i ≤ N → fixation N a b c d w i = (i : ℝ) / N) ∧
    (a = b → c = d → ratio N a b c d w 1 ≠ 1 → fixation N a b c d w 1 =
      WantedExt.Biology.Ecology.IsothermalTheoremWanted.moranFixation
        (ratio N a b c d w 1) N) ∧
    (1 < ratio N a b c d w 1 → 1 < ratio N a b c d w (N - 1) →
      1 / (N : ℝ) < fixation N a b c d w 1 ∧ 1 - fixation N a b c d w (N - 1) < 1 / (N : ℝ)) ∧
    (ratio N a b c d w 1 < 1 → ratio N a b c d w (N - 1) < 1 →
      fixation N a b c d w 1 < 1 / (N : ℝ) ∧ 1 / (N : ℝ) < 1 - fixation N a b c d w (N - 1)) ∧
    (1 < ratio N a b c d w 1 → ratio N a b c d w (N - 1) < 1 →
      ¬(fixation N a b c d w 1 < 1 / (N : ℝ) ∧
        1 - fixation N a b c d w (N - 1) < 1 / (N : ℝ))) ∧
    (ratio N a b c d w 1 < 1 → 1 < ratio N a b c d w (N - 1) →
      ¬(1 / (N : ℝ) < fixation N a b c d w 1 ∧
        1 / (N : ℝ) < 1 - fixation N a b c d w (N - 1))) ∧
    (ratio N a b c d w 1 ≠ 1 → ratio N a b c d w (N - 1) ≠ 1 →
      fixation N a b c d w 1 ≠ 1 / (N : ℝ) →
      1 - fixation N a b c d w (N - 1) ≠ 1 / (N : ℝ) →
      (1 < ratio N a b c d w 1 ∧ 1 < ratio N a b c d w (N - 1) ∧
          1 / (N : ℝ) < fixation N a b c d w 1 ∧
          1 - fixation N a b c d w (N - 1) < 1 / (N : ℝ)) ∨
        (ratio N a b c d w 1 < 1 ∧ ratio N a b c d w (N - 1) < 1 ∧
          fixation N a b c d w 1 < 1 / (N : ℝ) ∧
          1 / (N : ℝ) < 1 - fixation N a b c d w (N - 1)) ∨
        (1 < ratio N a b c d w 1 ∧ ratio N a b c d w (N - 1) < 1 ∧
          1 / (N : ℝ) < fixation N a b c d w 1 ∧
          1 - fixation N a b c d w (N - 1) < 1 / (N : ℝ)) ∨
        (1 < ratio N a b c d w 1 ∧ ratio N a b c d w (N - 1) < 1 ∧
          fixation N a b c d w 1 < 1 / (N : ℝ) ∧
          1 / (N : ℝ) < 1 - fixation N a b c d w (N - 1)) ∨
        (1 < ratio N a b c d w 1 ∧ ratio N a b c d w (N - 1) < 1 ∧
          1 / (N : ℝ) < fixation N a b c d w 1 ∧
          1 / (N : ℝ) < 1 - fixation N a b c d w (N - 1)) ∨
        (ratio N a b c d w 1 < 1 ∧ 1 < ratio N a b c d w (N - 1) ∧
          1 / (N : ℝ) < fixation N a b c d w 1 ∧
          1 - fixation N a b c d w (N - 1) < 1 / (N : ℝ)) ∨
        (ratio N a b c d w 1 < 1 ∧ 1 < ratio N a b c d w (N - 1) ∧
          fixation N a b c d w 1 < 1 / (N : ℝ) ∧
          1 / (N : ℝ) < 1 - fixation N a b c d w (N - 1)) ∨
        (ratio N a b c d w 1 < 1 ∧ 1 < ratio N a b c d w (N - 1) ∧
          fixation N a b c d w 1 < 1 / (N : ℝ) ∧
          1 - fixation N a b c d w (N - 1) < 1 / (N : ℝ))) ∧
    (ratio N a b c d w 1 < 1 → ratio N a b c d w (N - 1) < 1 →
      (∀ i, 1 ≤ i → i < N → fixation N a b c d w i < (i : ℝ) / N) ∧
        ∀ i, 1 ≤ i → i < N → increment N a b c d w i < increment N a b c d w (i + 1)) ∧
    (1 < ratio N a b c d w 1 → 1 < ratio N a b c d w (N - 1) →
      (∀ i, 1 ≤ i → i < N → (i : ℝ) / N < fixation N a b c d w i) ∧
        ∀ i, 1 ≤ i → i < N → increment N a b c d w (i + 1) < increment N a b c d w i) ∧
    (1 < ratio N a b c d w 1 → ratio N a b c d w (N - 1) < 1 →
      (∃! istar, 1 ≤ istar ∧ istar < N ∧
          (∀ i, 1 ≤ i → i < istar →
            increment N a b c d w (i + 1) < increment N a b c d w i) ∧
          (∀ i, istar < i → i < N →
            increment N a b c d w i < increment N a b c d w (i + 1)) ∧
          increment N a b c d w istar ≤ increment N a b c d w (istar + 1)) ∧
        (1 / (N : ℝ) < fixation N a b c d w 1 →
          1 / (N : ℝ) < 1 - fixation N a b c d w (N - 1) →
          ∃! ibar, 2 ≤ ibar ∧ ibar < N ∧
            (∀ i, 1 ≤ i → i < ibar → (i : ℝ) / N ≤ fixation N a b c d w i) ∧
            ∀ i, ibar ≤ i → i < N → fixation N a b c d w i < (i : ℝ) / N) ∧
        (1 / (N : ℝ) < fixation N a b c d w 1 →
          1 - fixation N a b c d w (N - 1) < 1 / (N : ℝ) →
          ∀ i, 1 ≤ i → i < N → (i : ℝ) / N < fixation N a b c d w i) ∧
        (fixation N a b c d w 1 < 1 / (N : ℝ) →
          1 / (N : ℝ) < 1 - fixation N a b c d w (N - 1) →
          ∀ i, 1 ≤ i → i < N → fixation N a b c d w i < (i : ℝ) / N)) ∧
    (ratio N a b c d w 1 < 1 → 1 < ratio N a b c d w (N - 1) →
      (∃! istar, 1 ≤ istar ∧ istar < N ∧
          (∀ i, 1 ≤ i → i < istar →
            increment N a b c d w i < increment N a b c d w (i + 1)) ∧
          (∀ i, istar < i → i < N →
            increment N a b c d w (i + 1) < increment N a b c d w i) ∧
          increment N a b c d w (istar + 1) ≤ increment N a b c d w istar) ∧
        (fixation N a b c d w 1 < 1 / (N : ℝ) →
          1 - fixation N a b c d w (N - 1) < 1 / (N : ℝ) →
          ∃! ibar, 2 ≤ ibar ∧ ibar < N ∧
            (∀ i, 1 ≤ i → i < ibar → fixation N a b c d w i ≤ (i : ℝ) / N) ∧
            ∀ i, ibar ≤ i → i < N → (i : ℝ) / N < fixation N a b c d w i) ∧
        (1 / (N : ℝ) < fixation N a b c d w 1 →
          1 - fixation N a b c d w (N - 1) < 1 / (N : ℝ) →
          ∀ i, 1 ≤ i → i < N → (i : ℝ) / N < fixation N a b c d w i) ∧
        (fixation N a b c d w 1 < 1 / (N : ℝ) →
          1 / (N : ℝ) < 1 - fixation N a b c d w (N - 1) →
          ∀ i, 1 ≤ i → i < N → fixation N a b c d w i < (i : ℝ) / N)) ∧
    ∀ j, 1 ≤ j → j + 1 < N →
      (∀ i, 1 ≤ i → i ≤ j → increment N a b c d w (i + 1) < increment N a b c d w i) →
      (∀ i, j < i → i < N → increment N a b c d w i < increment N a b c d w (i + 1)) →
      ((∀ i, 1 ≤ i → i < j → increment N a b c d w (i + 1) < increment N a b c d w i) ∧
          ∀ i, j < i → i < N → increment N a b c d w i < increment N a b c d w (i + 1)) ∧
        (∀ i, 1 ≤ i → i < j + 1 → increment N a b c d w (i + 1) < increment N a b c d w i) ∧
          ∀ i, j + 1 < i → i < N →
            increment N a b c d w i < increment N a b c d w (i + 1) := by
  have hNpos : (0 : ℝ) < N := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hcastN : ((N - 1 : ℕ) : ℝ) / N = 1 - 1 / N := by
    rw [cast_pred hN]
    field_simp
  have hcast1 : ((1 : ℕ) : ℝ) / N = 1 / N := by norm_num
  -- the shapes in the dominance scenarios
  have hdomB : ∀ _ : ratio N a b c d w 1 < 1, ∀ _ : ratio N a b c d w (N - 1) < 1,
      (∀ i, 1 ≤ i → i < N → fixation N a b c d w i < (i : ℝ) / N) ∧
        ∀ i, 1 ≤ i → i < N → increment N a b c d w i < increment N a b c d w (i + 1) := by
    intro h1 h2
    refine ⟨fun i hi0 hiN => fixation_lt_div_of_dominance_B hN ha hb hc hd hw0 hw1 h1 h2 hi0 hiN,
      fun i hi0 hiN => ?_⟩
    exact lt_increment_of_ratio_lt_one hN ha hb hc hd hw0 hw1 hi0 hiN
      (ratio_lt_one_of_ends hN hc hd hw0 hw1 h1 h2 hi0 hiN)
  have hdomA : ∀ _ : 1 < ratio N a b c d w 1, ∀ _ : 1 < ratio N a b c d w (N - 1),
      (∀ i, 1 ≤ i → i < N → (i : ℝ) / N < fixation N a b c d w i) ∧
        ∀ i, 1 ≤ i → i < N → increment N a b c d w (i + 1) < increment N a b c d w i := by
    intro h1 h2
    refine ⟨fun i hi0 hiN => div_lt_fixation_of_dominance_A hN ha hb hc hd hw0 hw1 h1 h2 hi0 hiN,
      fun i hi0 hiN => ?_⟩
    exact increment_lt_of_one_lt_ratio hN ha hb hc hd hw0 hw1 hi0 hiN
      (one_lt_ratio_of_ends hN hc hd hw0 hw1 h1 h2 hi0 hiN)
  refine ⟨fun i => tendsto_pow_gameMatrix_last hN ha hb hc hd hw0 hw1 i, fixation_zero,
    fixation_last hN ha hb hc hd hw0 hw1,
    fun i hi0 hiN => increment_succ hN ha hb hc hd hw0 hw1 hi0 hiN,
    fixation_one_eq hN ha hb hc hd hw0 hw1,
    fun hw i hi => fixation_eq_of_neutral hN ha hb hc hd hw0 hw1 hw hi,
    fun hab hcd hr => fixation_one_eq_moranFixation hN ha hb hc hd hw0 hw1 hab hcd hr,
    ?_, ?_, ?_, ?_, ?_, hdomB, hdomA, ?_, ?_, ?_⟩
  · -- `B →→ A` forces `ρ_A > 1/N` and `ρ_B < 1/N`
    intro h1 h2
    obtain ⟨habove, -⟩ := hdomA h1 h2
    have hone := habove 1 le_rfl (by omega)
    have hlast := habove (N - 1) (by omega) (by omega)
    rw [hcast1] at hone
    rw [hcastN] at hlast
    exact ⟨hone, by linarith⟩
  · -- `B ←← A` forces `ρ_A < 1/N` and `ρ_B > 1/N`
    intro h1 h2
    obtain ⟨hbelow, -⟩ := hdomB h1 h2
    have hone := hbelow 1 le_rfl (by omega)
    have hlast := hbelow (N - 1) (by omega) (by omega)
    rw [hcast1] at hone
    rw [hcastN] at hlast
    exact ⟨hone, by linarith⟩
  · -- the coexistence invasion scenario excludes `ρ_A < 1/N` with `ρ_B < 1/N`
    rintro h1 h2 ⟨hA, hB⟩
    have hstart : fixation N a b c d w 1 < ((1 : ℕ) : ℝ) / N := by rw [hcast1]; exact hA
    have := fixation_lt_div_of_coexistence hN ha hb hc hd hw0 hw1 h1 h2 (j := 1) (k := N - 1)
      le_rfl (by omega) (by omega) hstart
    rw [hcastN] at this
    linarith
  · -- the coordination invasion scenario excludes `ρ_A > 1/N` with `ρ_B > 1/N`
    rintro h1 h2 ⟨hA, hB⟩
    have hstart : ((1 : ℕ) : ℝ) / N < fixation N a b c d w 1 := by rw [hcast1]; exact hA
    have := div_lt_fixation_of_coordination hN ha hb hc hd hw0 hw1 h1 h2 (j := 1) (k := N - 1)
      le_rfl (by omega) (by omega) hstart
    rw [hcastN] at this
    linarith
  · -- of the sixteen combinations of signs only these eight occur
    intro hr1 hr2 hA hB
    have hcoex : 1 < ratio N a b c d w 1 → ratio N a b c d w (N - 1) < 1 →
        ¬(fixation N a b c d w 1 < 1 / (N : ℝ) ∧
          1 - fixation N a b c d w (N - 1) < 1 / (N : ℝ)) := by
      rintro h1 h2 ⟨hA', hB'⟩
      have hstart : fixation N a b c d w 1 < ((1 : ℕ) : ℝ) / N := by rw [hcast1]; exact hA'
      have := fixation_lt_div_of_coexistence hN ha hb hc hd hw0 hw1 h1 h2 (j := 1) (k := N - 1)
        le_rfl (by omega) (by omega) hstart
      rw [hcastN] at this
      linarith
    have hcoord : ratio N a b c d w 1 < 1 → 1 < ratio N a b c d w (N - 1) →
        ¬(1 / (N : ℝ) < fixation N a b c d w 1 ∧
          1 / (N : ℝ) < 1 - fixation N a b c d w (N - 1)) := by
      rintro h1 h2 ⟨hA', hB'⟩
      have hstart : ((1 : ℕ) : ℝ) / N < fixation N a b c d w 1 := by rw [hcast1]; exact hA'
      have := div_lt_fixation_of_coordination hN ha hb hc hd hw0 hw1 h1 h2 (j := 1) (k := N - 1)
        le_rfl (by omega) (by omega) hstart
      rw [hcastN] at this
      linarith
    rcases lt_or_gt_of_ne hr1 with h1 | h1 <;> rcases lt_or_gt_of_ne hr2 with h2 | h2
    · -- `B ←← A`
      obtain ⟨hbelow, -⟩ := hdomB h1 h2
      have hone := hbelow 1 le_rfl (by omega)
      have hlast := hbelow (N - 1) (by omega) (by omega)
      rw [hcast1] at hone
      rw [hcastN] at hlast
      exact Or.inr (Or.inl ⟨h1, h2, hone, by linarith⟩)
    · -- `B ←→ A`
      rcases lt_or_gt_of_ne hA with hA' | hA' <;> rcases lt_or_gt_of_ne hB with hB' | hB'
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, h2, hA', hB'⟩))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, hA', hB'⟩))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, hA', hB'⟩)))))
      · exact absurd ⟨hA', hB'⟩ (hcoord h1 h2)
    · -- `B →← A`
      rcases lt_or_gt_of_ne hA with hA' | hA' <;> rcases lt_or_gt_of_ne hB with hB' | hB'
      · exact absurd ⟨hA', hB'⟩ (hcoex h1 h2)
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, hA', hB'⟩)))
      · exact Or.inr (Or.inr (Or.inl ⟨h1, h2, hA', hB'⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, hA', hB'⟩))))
    · -- `B →→ A`
      obtain ⟨habove, -⟩ := hdomA h1 h2
      have hone := habove 1 le_rfl (by omega)
      have hlast := habove (N - 1) (by omega) (by omega)
      rw [hcast1] at hone
      rw [hcastN] at hlast
      exact Or.inl ⟨h1, h2, hone, by linarith⟩
  · -- the coexistence scenarios
    intro h1 h2
    obtain ⟨m, hm1, hmN, hmlt, hmle, hmgt⟩ := exists_pivot_coexistence hN hc hd hw0 hw1 h1 h2
    have hpivot : ∀ i, 1 ≤ i → i < m →
        increment N a b c d w (i + 1) < increment N a b c d w i := fun i hi0 him =>
      increment_lt_of_one_lt_ratio hN ha hb hc hd hw0 hw1 hi0 (by omega) (hmlt i hi0 him)
    have hpivot' : ∀ i, m < i → i < N →
        increment N a b c d w i < increment N a b c d w (i + 1) := fun i hmi hiN =>
      lt_increment_of_ratio_lt_one hN ha hb hc hd hw0 hw1 (by omega) hiN (hmgt i hmi hiN)
    have hpivot'' : increment N a b c d w m ≤ increment N a b c d w (m + 1) :=
      le_increment_of_ratio_le_one hN ha hb hc hd hw0 hw1 (by omega) hmN hmle
    refine ⟨⟨m, ⟨hm1, hmN, hpivot, hpivot', hpivot''⟩, ?_⟩, ?_, ?_, ?_⟩
    · -- the inflection point is unique
      rintro y ⟨hy1, hyN, hydec, hyinc, hymid⟩
      by_contra hne
      rcases Nat.lt_or_ge y m with hlt | hge
      · exact absurd hymid (not_le.2 (hpivot y hy1 hlt))
      · have hgt : m < y := by omega
        exact absurd hpivot'' (not_le.2 (hydec m hm1 hgt))
    · -- scenario `⇒⇐`: the graph crosses the neutral line exactly once
      intro hA hB
      classical
      have hBlast : fixation N a b c d w (N - 1) < ((N - 1 : ℕ) : ℝ) / N := by
        rw [hcastN]; linarith
      have hex : ∃ i, 1 ≤ i ∧ i < N ∧ fixation N a b c d w i < (i : ℝ) / N :=
        ⟨N - 1, by omega, by omega, hBlast⟩
      obtain ⟨hf1, hfN, hflt⟩ := Nat.find_spec hex
      have hne1 : Nat.find hex ≠ 1 := by
        intro h
        rw [h, hcast1] at hflt
        linarith
      have hbelow : ∀ i, Nat.find hex ≤ i → i < N → fixation N a b c d w i < (i : ℝ) / N :=
        fun i hi hiN =>
          fixation_lt_div_of_coexistence hN ha hb hc hd hw0 hw1 h1 h2 hf1 hi hiN hflt
      have habove : ∀ i, 1 ≤ i → i < Nat.find hex → (i : ℝ) / N ≤ fixation N a b c d w i := by
        intro i hi0 hi
        by_contra hcon
        push Not at hcon
        exact Nat.find_min hex hi ⟨hi0, by omega, hcon⟩
      refine ⟨Nat.find hex, ⟨by omega, hfN, habove, hbelow⟩, ?_⟩
      rintro y ⟨hy2, hyN, hyabove, hybelow⟩
      by_contra hne
      rcases Nat.lt_or_ge y (Nat.find hex) with hlt | hge
      · exact absurd (hybelow y le_rfl hyN) (not_lt.2 (habove y (by omega) hlt))
      · have hgt : Nat.find hex < y := by omega
        exact absurd (hbelow (Nat.find hex) le_rfl hfN)
          (not_lt.2 (hyabove (Nat.find hex) hf1 hgt))
    · -- scenario `⇒⇒`: the graph stays above the neutral line
      intro hA hB i hi0 hiN
      by_contra hcon
      push Not at hcon
      have := fixation_le_div_of_coexistence hN ha hb hc hd hw0 hw1 h1 h2 (j := i) (k := N - 1)
        hi0 (by omega) (by omega) hcon
      rw [hcastN] at this
      linarith
    · -- scenario `⇐⇐`: the graph stays below the neutral line
      intro hA hB i hi0 hiN
      have hstart : fixation N a b c d w 1 < ((1 : ℕ) : ℝ) / N := by rw [hcast1]; exact hA
      exact fixation_lt_div_of_coexistence hN ha hb hc hd hw0 hw1 h1 h2 (j := 1) le_rfl
        hi0 hiN hstart
  · -- the coordination scenarios
    intro h1 h2
    obtain ⟨m, hm1, hmN, hmlt, hmle, hmgt⟩ := exists_pivot_coordination hN hc hd hw0 hw1 h1 h2
    have hpivot : ∀ i, 1 ≤ i → i < m →
        increment N a b c d w i < increment N a b c d w (i + 1) := fun i hi0 him =>
      lt_increment_of_ratio_lt_one hN ha hb hc hd hw0 hw1 hi0 (by omega) (hmlt i hi0 him)
    have hpivot' : ∀ i, m < i → i < N →
        increment N a b c d w (i + 1) < increment N a b c d w i := fun i hmi hiN =>
      increment_lt_of_one_lt_ratio hN ha hb hc hd hw0 hw1 (by omega) hiN (hmgt i hmi hiN)
    have hpivot'' : increment N a b c d w (m + 1) ≤ increment N a b c d w m :=
      increment_le_of_one_le_ratio hN ha hb hc hd hw0 hw1 (by omega) hmN hmle
    refine ⟨⟨m, ⟨hm1, hmN, hpivot, hpivot', hpivot''⟩, ?_⟩, ?_, ?_, ?_⟩
    · rintro y ⟨hy1, hyN, hyinc, hydec, hymid⟩
      by_contra hne
      rcases Nat.lt_or_ge y m with hlt | hge
      · exact absurd hymid (not_le.2 (hpivot y hy1 hlt))
      · have hgt : m < y := by omega
        exact absurd hpivot'' (not_le.2 (hyinc m hm1 hgt))
    · -- scenario `⇐⇒`: the graph crosses the neutral line exactly once, from below
      intro hA hB
      classical
      have hBlast : ((N - 1 : ℕ) : ℝ) / N < fixation N a b c d w (N - 1) := by
        rw [hcastN]; linarith
      have hex : ∃ i, 1 ≤ i ∧ i < N ∧ (i : ℝ) / N < fixation N a b c d w i :=
        ⟨N - 1, by omega, by omega, hBlast⟩
      obtain ⟨hf1, hfN, hflt⟩ := Nat.find_spec hex
      have hne1 : Nat.find hex ≠ 1 := by
        intro h
        rw [h, hcast1] at hflt
        linarith
      have habove : ∀ i, Nat.find hex ≤ i → i < N → (i : ℝ) / N < fixation N a b c d w i :=
        fun i hi hiN =>
          div_lt_fixation_of_coordination hN ha hb hc hd hw0 hw1 h1 h2 hf1 hi hiN hflt
      have hbelow : ∀ i, 1 ≤ i → i < Nat.find hex → fixation N a b c d w i ≤ (i : ℝ) / N := by
        intro i hi0 hi
        by_contra hcon
        push Not at hcon
        exact Nat.find_min hex hi ⟨hi0, by omega, hcon⟩
      refine ⟨Nat.find hex, ⟨by omega, hfN, hbelow, habove⟩, ?_⟩
      rintro y ⟨hy2, hyN, hybelow, hyabove⟩
      by_contra hne
      rcases Nat.lt_or_ge y (Nat.find hex) with hlt | hge
      · exact absurd (hyabove y le_rfl hyN) (not_lt.2 (hbelow y (by omega) hlt))
      · have hgt : Nat.find hex < y := by omega
        exact absurd (habove (Nat.find hex) le_rfl hfN)
          (not_lt.2 (hybelow (Nat.find hex) hf1 hgt))
    · -- scenario `⇒⇒`: the graph stays above the neutral line
      intro hA hB i hi0 hiN
      have hstart : ((1 : ℕ) : ℝ) / N < fixation N a b c d w 1 := by rw [hcast1]; exact hA
      exact div_lt_fixation_of_coordination hN ha hb hc hd hw0 hw1 h1 h2 (j := 1) le_rfl
        hi0 hiN hstart
    · -- scenario `⇐⇐`: the graph stays below the neutral line
      intro hA hB i hi0 hiN
      by_contra hcon
      push Not at hcon
      have := div_le_fixation_of_coordination hN ha hb hc hd hw0 hw1 h1 h2 (j := i) (k := N - 1)
        hi0 (by omega) (by omega) hcon
      rw [hcastN] at this
      linarith
  · -- the first two conditions alone do not determine the inflection point
    intro j hj1 hjN hdec hinc
    exact ⟨⟨fun i hi0 hij => hdec i hi0 (by omega), hinc⟩,
      fun i hi0 hij => hdec i hi0 (by omega), fun i hij hiN => hinc i (by omega) hiN⟩

end Scenarios

/-! ### An example where the graph crosses the neutral line at `N - 1` -/

-- With `N = 3`, `w = 1` and the pay-off matrix `!![23/4, 33/4; 10, 1]` the invasion scenario is
-- `B →← A` with `ρ_A > 1/N` and `ρ_B > 1/N`, and the graph crosses the neutral line at
-- `N - 1 = 2`: the crossing index of item 7 of `moranGame_fixation_graph_shapes` can be `N - 1`,
-- which the source's range `{2, …, N-2}` excludes.
theorem crossing_at_pred_example :
    1 < ratio 3 (23 / 4) (33 / 4) 10 1 1 1 ∧ ratio 3 (23 / 4) (33 / 4) 10 1 1 2 < 1 ∧
      1 / (3 : ℝ) < fixation 3 (23 / 4) (33 / 4) 10 1 1 1 ∧
      1 / (3 : ℝ) < 1 - fixation 3 (23 / 4) (33 / 4) 10 1 1 2 ∧
      fixation 3 (23 / 4) (33 / 4) 10 1 1 2 < 2 / (3 : ℝ) := by
  norm_num [ratio, fixation, scale, rho, up, down, fitA, fitB, Finset.sum_range_succ,
    Finset.prod_range_succ]

end Domains.Biology.Ecology.MoranGameGraphShapes
