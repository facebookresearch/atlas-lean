/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.PowApplyPos
public import MathlibExt.Probability.MarkovChain.AbsorptionProbability
public import MathlibExt.Probability.MarkovChain.BirthDeathAbsorption
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Comparison of a finite Markov chain with a birth–death chain

Let `P` be a stochastic matrix on a finite state space `X` and `κ : X → ℕ` a level that one step
of the chain changes by at most one. At a state `x`, let `Z⁺(x)` and `Z⁻(x)` be the probabilities
that one step raises and lowers the level. A birth–death chain on `{0, …, N}` has the transition
matrix `Matrix.of (BirthDeathChain.prob a b N)`, with up-step weights `a` and down-step weights
`b`. When `0 ≤ a i`, `0 ≤ b i` and `a i + b i ≤ 1` for `i ≤ N`, and `a 0 = b 0 = a N = b N = 0`,
this matrix is stochastic, its endpoints `0` and `N` absorb, and
`BirthDeathChain.fixationProb a b N i` is the probability `φ i` that the chain started at `i` is
absorbed at `N`
(`BirthDeathChain.tendsto_fixationProb`). Under these conditions, suppose that every state outside
a set `B` reaches `B`, that `a (κ x) ≤ Z⁺(x)` and `Z⁻(x) ≤ b (κ x)` at every state `x ∉ B`, and
that `b i > 0` at the interior states `0 < i < N`. Then every solution `u` of the first-step
equations `u(x) = ∑_y P(x, y) u(y)` outside `B` with `φ (κ z) ≤ u(z)` on `B` satisfies
`φ (κ x) ≤ u(x)` at every state. With `Z⁺(x) ≤ a (κ x)` and `b (κ x) ≤ Z⁻(x)` instead, `a i > 0`
at the interior states and `u(z) ≤ φ (κ z)` on `B`, it satisfies `u(x) ≤ φ (κ x)`. Neither bound
needs a coupling of the two chains: `φ ∘ κ` is subharmonic (resp. superharmonic) for `P`, and the
maximum principle for subharmonic functions (`Matrix.nonpos_of_subharmonic`) does the rest.

## Main results

The results on `BirthDeathChain.fixationProb a b N` other than its definition assume the
conditions above on `a` and `b`.

* `BirthDeathChain.fixationProb`: the `limUnder` of the entries `Pⁿ(i, N)` of the powers of the
  chain's matrix.
* `BirthDeathChain.tendsto_fixationProb`: these entries converge to it, so it is the probability
  of absorption at `N`.
* `BirthDeathChain.fixationProb_eq_firstStep`: it solves the first-step equations at the
  interior states.
* `BirthDeathChain.eq_fixationProb_of_up_pos`: for up-step weights positive at the interior
  states, it is the only solution with the boundary values `0` at `0` and `1` at `N`.
* `BirthDeathChain.fixationProb_le_succ_of_down_pos`,
  `BirthDeathChain.fixationProb_le_succ_of_up_pos`: it increases with the initial state when the
  down-step (resp. up-step) weights are positive at the interior states.
* `BirthDeathChain.fixationProb_comp_le_of_comparison`,
  `BirthDeathChain.le_fixationProb_comp_of_comparison`: the comparison bounds.

## References

* E. M. Ferreira and A. G. M. Neves, *Fixation probabilities for the Moran process with three or
  more strategies: general and coupling results*, J. Math. Biol. 81 (2020), 277–314,
  arXiv:1811.09552, Theorems 2 and 3, which prove the comparison bounds for the level of a
  three-type Moran process by a coupling, under the further conditions `a (i - 1) ≤ 1 - Z⁻(x)`
  (resp. `b (i + 1) ≤ 1 - Z⁺(x)`) at the states `x` of level `i`, which the argument here does
  without.
* D. A. Levin, Y. Peres and E. L. Wilmer, *Markov Chains and Mixing Times*, 2nd ed., American
  Mathematical Society (2017), proof of Proposition 9.1 (the maximum principle).
-/

@[expose] public section

open Finset Filter Topology

namespace Matrix

variable {X : Type*} [Fintype X] {P : Matrix X X ℝ}

-- One step of a chain that changes a level `κ` by at most one: for every `f : ℕ → ℝ`,
-- `∑_y P(x, y) f(κ y) = f(κ x) + (f(κ x + 1) - f(κ x)) Z⁺(x) - (f(κ x) - f(κ x - 1)) Z⁻(x)`,
-- where `Z⁺(x)` and `Z⁻(x)` are the total weights `P(x, y)` of the steps that raise and lower the
-- level; `P` need not be stochastic, only its row at `x` must add up to `1`.
theorem sum_mul_comp_eq_of_skipFree {x : X} (hrow : ∑ y, P x y = 1) {κ : X → ℕ}
    (hκ : ∀ y, P x y ≠ 0 → κ y ≤ κ x + 1 ∧ κ x ≤ κ y + 1) (f : ℕ → ℝ) :
    ∑ y, P x y * f (κ y) = f (κ x) + (f (κ x + 1) - f (κ x)) * ∑ y with κ y = κ x + 1, P x y -
      (f (κ x) - f (κ x - 1)) * ∑ y with κ y + 1 = κ x, P x y := by
  have hterm (y : X) : P x y * f (κ y) = P x y * f (κ x) +
      (f (κ x + 1) - f (κ x)) * (if κ y = κ x + 1 then P x y else 0) -
      (f (κ x) - f (κ x - 1)) * (if κ y + 1 = κ x then P x y else 0) := by
    by_cases h0 : P x y = 0
    · simp [h0]
    obtain ⟨h1, h2⟩ := hκ y h0
    rcases (show κ y = κ x + 1 ∨ κ y = κ x ∨ κ y + 1 = κ x by omega) with h | h | h
    · have h' : ¬ κ y + 1 = κ x := by omega
      rw [ite_eq_left h, ite_eq_right h', h]
      ring
    · have h' : ¬ κ y + 1 = κ x := by omega
      have h'' : ¬ κ y = κ x + 1 := by omega
      rw [ite_eq_right h', ite_eq_right h'', h]
      ring
    · have h' : ¬ κ y = κ x + 1 := by omega
      have hy : κ y = κ x - 1 := by omega
      rw [ite_eq_right h', ite_eq_left h, hy]
      ring
  rw [sum_congr rfl fun y _ => hterm y, sum_sub_distrib, sum_add_distrib, ← sum_mul, hrow,
    one_mul, ← mul_sum, ← mul_sum, sum_filter, sum_filter]

end Matrix

namespace MathlibExt.Probability.BirthDeathChain

variable {a b : ℕ → ℝ} {N : ℕ}

/-- **Fixation probability of a birth–death chain.** For `i ≤ N`, the limit `limUnder atTop` of
the entry `Pⁿ(i, N)` of the `n`-th power of the matrix `P = Matrix.of (BirthDeathChain.prob a b N)`
on the states `Fin (N + 1)` (`limUnder` takes an unspecified value where the limit does not
exist); for `i > N`, the value at `N`. The definition accepts any real weights `a` and `b`.

Source: E. M. Ferreira and A. G. M. Neves, J. Math. Biol. 81 (2020), 277–314 (arXiv:1811.09552),
Section 2.1 (the fixation probability `π_i` of a birth–death process); D. A. Levin, Y. Peres and
E. L. Wilmer, *Markov Chains and Mixing Times*, 2nd ed. (2017), Section 9.2 (absorption
probabilities). -/
noncomputable def fixationProb (a b : ℕ → ℝ) (N i : ℕ) : ℝ :=
  limUnder atTop fun n => (Matrix.of (prob a b N) ^ n) ⟨min i N, by omega⟩ (Fin.last N)

-- Beyond `N`, `BirthDeathChain.fixationProb` takes its value at `N`.
theorem fixationProb_of_le {i : ℕ} (hi : N ≤ i) : fixationProb a b N i = fixationProb a b N N := by
  simp only [fixationProb, min_eq_right hi, min_self]

-- On `{0, …, N}`, `BirthDeathChain.fixationProb` is the `limUnder` of the entries of the matrix
-- powers.
theorem fixationProb_coe (i : Fin (N + 1)) :
    fixationProb a b N i = limUnder atTop fun n => (Matrix.of (prob a b N) ^ n) i (Fin.last N) := by
  have : (⟨min (i : ℕ) N, by omega⟩ : Fin (N + 1)) = i :=
    Fin.ext (min_eq_left (Nat.lt_succ_iff.mp i.isLt))
  simp only [fixationProb, this]

-- The entries of the chain's matrix are nonnegative when the weights are nonnegative and add up to
-- at most `1` at every state.
private theorem matrix_nonneg (hle : ∀ i ≤ N, 0 ≤ a i ∧ 0 ≤ b i ∧ a i + b i ≤ 1)
    (i j : Fin (N + 1)) : 0 ≤ Matrix.of (prob a b N) i j := by
  obtain ⟨ha, hb, hab⟩ := hle i (Nat.lt_succ_iff.mp i.isLt)
  change 0 ≤ prob a b N i j
  unfold prob
  split_ifs
  · exact ha
  · exact hb
  · linarith
  · exact le_rfl

-- Under the conditions on the weights, the chain's matrix is stochastic.
private theorem matrix_mem_rowStochastic (hle : ∀ i ≤ N, 0 ≤ a i ∧ 0 ≤ b i ∧ a i + b i ≤ 1)
    (ha0 : a 0 = 0) (hb0 : b 0 = 0) (haN : a N = 0) (hbN : b N = 0) :
    Matrix.of (prob a b N) ∈ Matrix.rowStochastic ℝ (Fin (N + 1)) := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  refine ⟨matrix_nonneg hle, fun i => ?_⟩
  change ∑ j, prob a b N i j = 1
  by_cases hi0 : (i : ℕ) = 0
  · obtain rfl : i = 0 := Fin.ext hi0
    simp [prob_zero ha0 hb0]
  by_cases hiN : (i : ℕ) = N
  · obtain rfl : i = Fin.last N := Fin.ext hiN
    simp [prob_last haN hbN]
  simpa using sum_prob_mul (a := a) (b := b) i (Nat.pos_of_ne_zero hi0)
    (lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt) hiN) (fun _ => 1)

-- With no step from `0`, that endpoint absorbs.
private theorem matrix_zero_zero (ha0 : a 0 = 0) (hb0 : b 0 = 0) :
    Matrix.of (prob a b N) 0 0 = 1 := by
  change prob a b N 0 0 = 1
  rw [prob_zero ha0 hb0]
  simp

-- With no step from `N`, that endpoint absorbs.
private theorem matrix_last_last (haN : a N = 0) (hbN : b N = 0) :
    Matrix.of (prob a b N) (Fin.last N) (Fin.last N) = 1 := by
  change prob a b N (Fin.last N) (Fin.last N) = 1
  rw [prob_last haN hbN]
  simp

-- With up-step weights positive at the interior states, every state but `0` reaches `N`.
private theorem exists_pow_pos_last (hle : ∀ i ≤ N, 0 ≤ a i ∧ 0 ≤ b i ∧ a i + b i ≤ 1)
    (hpos : ∀ m, 0 < m → m < N → 0 < a m) (i : Fin (N + 1)) (hi : 0 < (i : ℕ)) :
    ∃ n, 0 < (Matrix.of (prob a b N) ^ n) i (Fin.last N) := by
  rw [Matrix.exists_pow_apply_pos_iff_reflTransGen (matrix_nonneg hle)]
  suffices key : ∀ k, ∀ i : Fin (N + 1), (i : ℕ) + k = N → 0 < (i : ℕ) →
      Relation.ReflTransGen (fun x y => 0 < Matrix.of (prob a b N) x y) i (Fin.last N) from
    key (N - (i : ℕ)) i (by omega) hi
  intro k
  induction k with
  | zero =>
    intro i hik _
    obtain rfl : i = Fin.last N := Fin.ext (by simpa using hik)
    exact .refl
  | succ k ih =>
    intro i hik hi0
    have hiN : (i : ℕ) < N := by omega
    have hstep : 0 < Matrix.of (prob a b N) i ⟨(i : ℕ) + 1, by omega⟩ := by
      change 0 < prob a b N i _
      simp only [prob, ite_true]
      exact hpos i hi0 hiN
    exact .head hstep (ih ⟨(i : ℕ) + 1, by omega⟩ (by simp; omega) (by simp))

/-- **Fixation probabilities of a birth–death chain are limits.** Let `0 ≤ a i`, `0 ≤ b i` and
`a i + b i ≤ 1` for `i ≤ N`, and `a 0 = b 0 = a N = b N = 0`. Then `P = Matrix.of (prob a b N)`
is a stochastic matrix whose endpoints `0` and `N` absorb, and for every state `i` the entry
`Pⁿ(i, N)` converges to `BirthDeathChain.fixationProb a b N i` as `n → ∞`. As `N` absorbs,
`Pⁿ(i, N)` is the probability that the chain started at `i` has been absorbed at `N` by step `n`,
so `BirthDeathChain.fixationProb a b N i` is the probability that it is absorbed at `N`.

Source: derived here, from `Matrix.tendsto_pow_apply_of_absorbing`. -/
theorem tendsto_fixationProb (hle : ∀ i ≤ N, 0 ≤ a i ∧ 0 ≤ b i ∧ a i + b i ≤ 1)
    (ha0 : a 0 = 0) (hb0 : b 0 = 0) (haN : a N = 0) (hbN : b N = 0) (i : Fin (N + 1)) :
    Tendsto (fun n => (Matrix.of (prob a b N) ^ n) i (Fin.last N)) atTop
      (𝓝 (fixationProb a b N i)) := by
  rw [fixationProb_coe]
  exact Matrix.tendsto_pow_apply_of_absorbing (matrix_mem_rowStochastic hle ha0 hb0 haN hbN)
    (matrix_last_last haN hbN) i

-- Under the conditions on the weights, the fixation probability is `1` from `N`.
theorem fixationProb_self (hle : ∀ i ≤ N, 0 ≤ a i ∧ 0 ≤ b i ∧ a i + b i ≤ 1)
    (ha0 : a 0 = 0) (hb0 : b 0 = 0) (haN : a N = 0) (hbN : b N = 0) :
    fixationProb a b N N = 1 := by
  have := fixationProb_coe (a := a) (b := b) (Fin.last N)
  rw [Fin.val_last] at this
  rw [this]
  exact Matrix.limUnder_pow_apply_self_of_absorbing (matrix_mem_rowStochastic hle ha0 hb0 haN hbN)
    (matrix_last_last haN hbN)

-- Under the conditions on the weights and for `N ≠ 0`, the fixation probability is `0` from `0`.
theorem fixationProb_zero (hN : N ≠ 0) (hle : ∀ i ≤ N, 0 ≤ a i ∧ 0 ≤ b i ∧ a i + b i ≤ 1)
    (ha0 : a 0 = 0) (hb0 : b 0 = 0) (haN : a N = 0) (hbN : b N = 0) :
    fixationProb a b N 0 = 0 := by
  have := fixationProb_coe (a := a) (b := b) (0 : Fin (N + 1))
  rw [Fin.val_zero] at this
  rw [this]
  refine Matrix.limUnder_pow_apply_eq_zero_of_absorbing
    (matrix_mem_rowStochastic hle ha0 hb0 haN hbN) (matrix_zero_zero ha0 hb0) fun h0 => hN ?_
  simpa using (congrArg Fin.val h0).symm

/-- **First-step equations of the fixation probability of a birth–death chain.** Let `0 ≤ a i`,
`0 ≤ b i` and `a i + b i ≤ 1` for `i ≤ N`, and `a 0 = b 0 = a N = b N = 0`. Then
`φ = BirthDeathChain.fixationProb a b N` satisfies
`φ i = a i φ (i + 1) + b i φ (i - 1) + (1 - a i - b i) φ i` at every interior state `0 < i < N`.

Source: derived here, from `Matrix.limUnder_pow_apply_eq_sum_of_absorbing`. -/
theorem fixationProb_eq_firstStep (hle : ∀ i ≤ N, 0 ≤ a i ∧ 0 ≤ b i ∧ a i + b i ≤ 1)
    (ha0 : a 0 = 0) (hb0 : b 0 = 0) (haN : a N = 0) (hbN : b N = 0) {i : ℕ} (hi0 : 0 < i)
    (hiN : i < N) :
    fixationProb a b N i = a i * fixationProb a b N (i + 1) + b i * fixationProb a b N (i - 1) +
      (1 - a i - b i) * fixationProb a b N i := by
  have hstep := Matrix.limUnder_pow_apply_eq_sum_of_absorbing
    (matrix_mem_rowStochastic hle ha0 hb0 haN hbN) (matrix_last_last haN hbN)
    (⟨i, by omega⟩ : Fin (N + 1))
  have hsum := sum_prob_mul (a := a) (b := b) (⟨i, by omega⟩ : Fin (N + 1)) hi0 hiN
    (fixationProb a b N)
  simp only [← fixationProb_coe, Matrix.of_apply] at hstep
  exact hstep.trans hsum

-- Under the conditions on the weights, the fixation probability is `1` from `N` onwards.
theorem fixationProb_of_le_eq_one (hle : ∀ i ≤ N, 0 ≤ a i ∧ 0 ≤ b i ∧ a i + b i ≤ 1)
    (ha0 : a 0 = 0) (hb0 : b 0 = 0) (haN : a N = 0) (hbN : b N = 0) {i : ℕ} (hi : N ≤ i) :
    fixationProb a b N i = 1 := by
  rw [fixationProb_of_le hi, fixationProb_self hle ha0 hb0 haN hbN]

-- Under the conditions on the weights, the first-step equation as a balance of increments at an
-- interior state.
theorem up_mul_sub_eq (hle : ∀ i ≤ N, 0 ≤ a i ∧ 0 ≤ b i ∧ a i + b i ≤ 1)
    (ha0 : a 0 = 0) (hb0 : b 0 = 0) (haN : a N = 0) (hbN : b N = 0) {i : ℕ} (hi0 : 0 < i)
    (hiN : i < N) :
    a i * (fixationProb a b N (i + 1) - fixationProb a b N i) =
      b i * (fixationProb a b N i - fixationProb a b N (i - 1)) := by
  have := fixationProb_eq_firstStep hle ha0 hb0 haN hbN hi0 hiN
  linarith

-- Telescoping: the increments of the fixation probability over `{0, …, N}` add up to `1`.
private theorem sum_increments (hN : N ≠ 0) (hle : ∀ i ≤ N, 0 ≤ a i ∧ 0 ≤ b i ∧ a i + b i ≤ 1)
    (ha0 : a 0 = 0) (hb0 : b 0 = 0) (haN : a N = 0) (hbN : b N = 0) :
    ∑ i ∈ range N, (fixationProb a b N (i + 1) - fixationProb a b N i) = 1 := by
  rw [sum_range_sub (fun i => fixationProb a b N i), fixationProb_self hle ha0 hb0 haN hbN,
    fixationProb_zero hN hle ha0 hb0 haN hbN, sub_zero]

/-- **Monotonicity of the fixation probability of a birth–death chain, from positive down-steps.**
Let `0 ≤ a i`, `0 ≤ b i` and `a i + b i ≤ 1` for `i ≤ N`, `a 0 = b 0 = a N = b N = 0`, and
`b i > 0` at every interior state `0 < i < N`. Then `φ i ≤ φ (i + 1)` for every `i`, where
`φ = BirthDeathChain.fixationProb a b N`.

Source: derived here: the first-step equations give
`φ i - φ (i - 1) = (a i / b i)(φ (i + 1) - φ i)`, so all increments have the sign of the last one,
and they add up to `φ N - φ 0 = 1`. -/
theorem fixationProb_le_succ_of_down_pos (hle : ∀ i ≤ N, 0 ≤ a i ∧ 0 ≤ b i ∧ a i + b i ≤ 1)
    (ha0 : a 0 = 0) (hb0 : b 0 = 0) (haN : a N = 0) (hbN : b N = 0)
    (hb : ∀ i, 0 < i → i < N → 0 < b i) (i : ℕ) :
    fixationProb a b N i ≤ fixationProb a b N (i + 1) := by
  have hone : ∀ {j}, N ≤ j → fixationProb a b N j = 1 := fun hj =>
    fixationProb_of_le_eq_one hle ha0 hb0 haN hbN hj
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    rw [hone (Nat.zero_le i), hone (Nat.zero_le (i + 1))]
  by_cases hiN : N ≤ i
  · rw [hone hiN, hone (by omega)]
  set φ := fixationProb a b N
  -- the sign of the last increment propagates down
  have hprop : ∀ k, k < N → (0 ≤ φ N - φ (N - 1) → 0 ≤ φ (N - 1 - k + 1) - φ (N - 1 - k)) ∧
      (φ N - φ (N - 1) ≤ 0 → φ (N - 1 - k + 1) - φ (N - 1 - k) ≤ 0) := by
    intro k
    induction k with
    | zero =>
      intro _
      have : N - 1 - 0 + 1 = N := by omega
      rw [this, Nat.sub_zero]
      exact ⟨id, id⟩
    | succ k ih =>
      intro hk
      obtain ⟨ih1, ih2⟩ := ih (by omega)
      set j := N - 1 - k with hj
      have hj0 : 0 < j := by omega
      have hjN : j < N := by omega
      have hbal := up_mul_sub_eq hle ha0 hb0 haN hbN hj0 hjN
      have hbj := hb j hj0 hjN
      have haj := (hle j hjN.le).1
      have hidx1 : N - 1 - (k + 1) + 1 = j := by omega
      have hidx2 : N - 1 - (k + 1) = j - 1 := by omega
      rw [hidx1, hidx2]
      constructor
      · intro hl
        have := ih1 hl
        have : 0 ≤ b j * (φ j - φ (j - 1)) := by rw [← hbal]; positivity
        exact nonneg_of_mul_nonneg_right (by linarith) hbj
      · intro hl
        have h1 := ih2 hl
        have : b j * (φ j - φ (j - 1)) ≤ 0 := by
          rw [← hbal]; exact mul_nonpos_of_nonneg_of_nonpos haj h1
        exact nonpos_of_mul_nonpos_right (by linarith) hbj
  have hlast : 0 ≤ φ N - φ (N - 1) := by
    by_contra! hneg
    have hall : ∀ m ∈ range N, φ (m + 1) - φ m ≤ 0 := by
      intro m hm
      have hm' := mem_range.mp hm
      have := (hprop (N - 1 - m) (by omega)).2 hneg.le
      rwa [show N - 1 - (N - 1 - m) = m by omega] at this
    have := sum_increments hN.ne' hle ha0 hb0 haN hbN
    have := sum_nonpos hall
    linarith
  have := (hprop (N - 1 - i) (by omega)).1 hlast
  rw [show N - 1 - (N - 1 - i) = i by omega] at this
  linarith

/-- **Monotonicity of the fixation probability of a birth–death chain, from positive up-steps.**
Let `0 ≤ a i`, `0 ≤ b i` and `a i + b i ≤ 1` for `i ≤ N`, `a 0 = b 0 = a N = b N = 0`, and
`a i > 0` at every interior state `0 < i < N`. Then `φ i ≤ φ (i + 1)` for every `i`, where
`φ = BirthDeathChain.fixationProb a b N`.

Source: derived here: the first-step equations give
`φ (i + 1) - φ i = (b i / a i)(φ i - φ (i - 1))`, so all increments have the sign of the first one,
and they add up to `φ N - φ 0 = 1`. -/
theorem fixationProb_le_succ_of_up_pos (hle : ∀ i ≤ N, 0 ≤ a i ∧ 0 ≤ b i ∧ a i + b i ≤ 1)
    (ha0 : a 0 = 0) (hb0 : b 0 = 0) (haN : a N = 0) (hbN : b N = 0)
    (ha : ∀ i, 0 < i → i < N → 0 < a i) (i : ℕ) :
    fixationProb a b N i ≤ fixationProb a b N (i + 1) := by
  have hone : ∀ {j}, N ≤ j → fixationProb a b N j = 1 := fun hj =>
    fixationProb_of_le_eq_one hle ha0 hb0 haN hbN hj
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    rw [hone (Nat.zero_le i), hone (Nat.zero_le (i + 1))]
  by_cases hiN : N ≤ i
  · rw [hone hiN, hone (by omega)]
  set φ := fixationProb a b N
  -- the sign of the first increment propagates up
  have hprop : ∀ k, k < N → (0 ≤ φ 1 - φ 0 → 0 ≤ φ (k + 1) - φ k) ∧
      (φ 1 - φ 0 ≤ 0 → φ (k + 1) - φ k ≤ 0) := by
    intro k
    induction k with
    | zero => intro _; exact ⟨id, id⟩
    | succ k ih =>
      intro hk
      obtain ⟨ih1, ih2⟩ := ih (by omega)
      have hk0 : 0 < k + 1 := by omega
      have hbal := up_mul_sub_eq hle ha0 hb0 haN hbN hk0 hk
      have hak := ha (k + 1) hk0 hk
      have hbk := (hle (k + 1) hk.le).2.1
      rw [Nat.add_sub_cancel] at hbal
      constructor
      · intro hl
        have := ih1 hl
        have : 0 ≤ a (k + 1) * (φ (k + 1 + 1) - φ (k + 1)) := by rw [hbal]; positivity
        exact nonneg_of_mul_nonneg_right (by linarith) hak
      · intro hl
        have h1 := ih2 hl
        have : a (k + 1) * (φ (k + 1 + 1) - φ (k + 1)) ≤ 0 := by
          rw [hbal]; exact mul_nonpos_of_nonneg_of_nonpos hbk h1
        exact nonpos_of_mul_nonpos_right (by linarith) hak
  have hfirst : 0 ≤ φ 1 - φ 0 := by
    by_contra! hneg
    have hall : ∀ m ∈ range N, φ (m + 1) - φ m ≤ 0 := fun m hm =>
      (hprop m (mem_range.mp hm)).2 hneg.le
    have := sum_increments hN.ne' hle ha0 hb0 haN hbN
    have := sum_nonpos hall
    linarith
  linarith [(hprop i (by omega)).1 hfirst]

/-- **Uniqueness of the fixation probability of a birth–death chain.** Let `0 ≤ a i`, `0 ≤ b i`
and `a i + b i ≤ 1` for `i ≤ N`, `a 0 = b 0 = a N = b N = 0`, and `a i > 0` at every interior
state `0 < i < N`. Then every `ψ : ℕ → ℝ` with `ψ 0 = 0`, `ψ N = 1` and
`ψ i = a i ψ (i + 1) + b i ψ (i - 1) + (1 - a i - b i) ψ i` at every interior state equals
`BirthDeathChain.fixationProb a b N` on `{0, …, N}`.

Source: derived here, from `Matrix.limUnder_pow_apply_eq_of_harmonic`: every interior state
reaches `N` by up-steps. -/
theorem eq_fixationProb_of_up_pos (hle : ∀ i ≤ N, 0 ≤ a i ∧ 0 ≤ b i ∧ a i + b i ≤ 1)
    (ha0 : a 0 = 0) (hb0 : b 0 = 0) (haN : a N = 0) (hbN : b N = 0)
    (ha : ∀ i, 0 < i → i < N → 0 < a i) {ψ : ℕ → ℝ} (h0 : ψ 0 = 0) (h1 : ψ N = 1)
    (hψ : ∀ i, 0 < i → i < N → ψ i = a i * ψ (i + 1) + b i * ψ (i - 1) + (1 - a i - b i) * ψ i)
    {i : ℕ} (hi : i ≤ N) : ψ i = fixationProb a b N i := by
  classical
  have hP := matrix_mem_rowStochastic hle ha0 hb0 haN hbN
  set B : Set (Fin (N + 1)) := {0, Fin.last N}
  have hB : ∀ x ∉ B, ∃ n, ∃ z ∈ B, 0 < (Matrix.of (prob a b N) ^ n) x z := by
    intro x hx
    have hx0 : (x : ℕ) ≠ 0 := fun h' => hx (by simp [B, Fin.ext_iff, h'])
    obtain ⟨n, hn⟩ := exists_pow_pos_last hle ha x (Nat.pos_of_ne_zero hx0)
    exact ⟨n, Fin.last N, by simp [B], hn⟩
  have habs : ∀ z ∈ B, Matrix.of (prob a b N) z z = 1 := by
    intro z hz
    rcases hz with rfl | rfl
    · exact matrix_zero_zero ha0 hb0
    · exact matrix_last_last haN hbN
  have hharm : ∀ x ∉ B, ψ x = ∑ y, Matrix.of (prob a b N) x y * ψ y := by
    intro x hx
    have hx0 : (x : ℕ) ≠ 0 := fun h' => hx (by simp [B, Fin.ext_iff, h'])
    have hxN : (x : ℕ) ≠ N := fun h' => hx (by simp [B, Fin.ext_iff, h'])
    simp only [Matrix.of_apply]
    rw [sum_prob_mul x (Nat.pos_of_ne_zero hx0) (lt_of_le_of_ne (Nat.lt_succ_iff.mp x.isLt) hxN)]
    exact hψ x (Nat.pos_of_ne_zero hx0) (lt_of_le_of_ne (Nat.lt_succ_iff.mp x.isLt) hxN)
  have hval := Matrix.limUnder_pow_apply_eq_of_harmonic hP habs hB (z := Fin.last N)
    (by simp [B]) (φ := fun y => ψ y) hharm (by simpa using h1) (by
      intro z hz hzl
      rcases hz with rfl | rfl
      · simpa using h0
      · exact absurd rfl hzl) ⟨i, by omega⟩
  rw [← fixationProb_coe] at hval
  exact hval.symm

variable {X : Type*} [Fintype X] [DecidableEq X] {P : Matrix X X ℝ}

/-- **Lower bound by a birth–death chain.** Let `P` be a stochastic matrix on a finite state space
`X`, `B` a set of states that every state `x ∉ B` reaches (`Pⁿ(x, z) > 0` for some `n` and some
`z ∈ B`), and `κ : X → ℕ` a level that one step changes by at most one: `P(x, y) ≠ 0` implies
`κ y ≤ κ x + 1` and `κ x ≤ κ y + 1`. Let `0 ≤ a i`, `0 ≤ b i` and `a i + b i ≤ 1` for `i ≤ N`,
`a 0 = b 0 = a N = b N = 0`, and `b i > 0` for `0 < i < N`, and let
`φ = BirthDeathChain.fixationProb a b N`. Suppose that at every `x ∉ B` the probability
`Z⁺(x) = ∑_{κ y = κ x + 1} P(x, y)` of raising the level is at least `a (κ x)`, and the probability
`Z⁻(x) = ∑_{κ y + 1 = κ x} P(x, y)` of lowering it is at most `b (κ x)`. Then every `u : X → ℝ`
with `u(x) = ∑_y P(x, y) u(y)` at every `x ∉ B` and `φ (κ z) ≤ u(z)` for every `z ∈ B` satisfies
`φ (κ x) ≤ u(x)` for every state `x`.

Source: E. M. Ferreira and A. G. M. Neves, J. Math. Biol. 81 (2020), 277–314 (arXiv:1811.09552),
Theorem 2, proves this by a coupling for a three-type Moran process, with `κ` its number of
individuals of the first type, `B` its absorbing states and `u` its fixation probability, under
the further condition `a (κ x - 1) ≤ 1 - Z⁻(x)`; the statement without that condition is derived
here, from `Matrix.nonpos_of_subharmonic`. -/
theorem fixationProb_comp_le_of_comparison (hP : P ∈ Matrix.rowStochastic ℝ X) {B : Set X}
    (hB : ∀ x ∉ B, ∃ n, ∃ z ∈ B, 0 < (P ^ n) x z)
    (hle : ∀ i ≤ N, 0 ≤ a i ∧ 0 ≤ b i ∧ a i + b i ≤ 1) (ha0 : a 0 = 0) (hb0 : b 0 = 0)
    (haN : a N = 0) (hbN : b N = 0) (hb : ∀ i, 0 < i → i < N → 0 < b i) {κ : X → ℕ}
    (hκ : ∀ x y, P x y ≠ 0 → κ y ≤ κ x + 1 ∧ κ x ≤ κ y + 1)
    (hup : ∀ x ∉ B, a (κ x) ≤ ∑ y with κ y = κ x + 1, P x y)
    (hdown : ∀ x ∉ B, ∑ y with κ y + 1 = κ x, P x y ≤ b (κ x)) {u : X → ℝ}
    (hu : ∀ x ∉ B, u x = ∑ y, P x y * u y) (huB : ∀ z ∈ B, fixationProb a b N (κ z) ≤ u z)
    (x : X) : fixationProb a b N (κ x) ≤ u x := by
  set φ := fixationProb a b N
  have hone : ∀ i, N ≤ i → φ i = 1 := fun i hi =>
    fixationProb_of_le_eq_one hle ha0 hb0 haN hbN hi
  have hmono := fixationProb_le_succ_of_down_pos hle ha0 hb0 haN hbN hb
  have key := Matrix.nonpos_of_subharmonic hP hB (d := fun y => φ (κ y) - u y) (fun y hy => ?_)
    (fun z hz => by linarith [huB z hz]) x
  · linarith
  have hexp := Matrix.sum_mul_comp_eq_of_skipFree (Matrix.sum_row_of_mem_rowStochastic hP y)
    (hκ y) φ
  have hZp : 0 ≤ ∑ z with κ z = κ y + 1, P y z :=
    sum_nonneg fun z _ => Matrix.nonneg_of_mem_rowStochastic hP
  have hZm : 0 ≤ ∑ z with κ z + 1 = κ y, P y z :=
    sum_nonneg fun z _ => Matrix.nonneg_of_mem_rowStochastic hP
  set Zp := ∑ z with κ z = κ y + 1, P y z
  set Zm := ∑ z with κ z + 1 = κ y, P y z
  have hsplit : ∑ z, P y z * (φ (κ z) - u z) = ∑ z, P y z * φ (κ z) - ∑ z, P y z * u z := by
    simp only [mul_sub, sum_sub_distrib]
  rw [hsplit, hexp, ← hu y hy]
  -- it remains to show `0 ≤ Δ⁺ Z⁺ - Δ⁻ Z⁻`
  have hdp := hmono (κ y)
  suffices 0 ≤ (φ (κ y + 1) - φ (κ y)) * Zp - (φ (κ y) - φ (κ y - 1)) * Zm by linarith
  rcases Nat.eq_zero_or_pos (κ y) with h0 | h0
  · have : Zm = 0 := by
      simp only [Zm]
      refine sum_eq_zero fun z hz => ?_
      simp only [mem_filter] at hz
      omega
    rw [this, mul_zero, sub_zero]
    exact mul_nonneg (by linarith) hZp
  rcases lt_or_ge (κ y) N with hlt | hge
  · have hbal := up_mul_sub_eq hle ha0 hb0 haN hbN h0 hlt
    have hdm : 0 ≤ φ (κ y) - φ (κ y - 1) := by
      have := hmono (κ y - 1)
      rw [Nat.sub_add_cancel h0] at this
      linarith
    have h1 : (φ (κ y + 1) - φ (κ y)) * a (κ y) ≤ (φ (κ y + 1) - φ (κ y)) * Zp :=
      mul_le_mul_of_nonneg_left (hup y hy) (by linarith)
    have h2 : (φ (κ y) - φ (κ y - 1)) * Zm ≤ (φ (κ y) - φ (κ y - 1)) * b (κ y) :=
      mul_le_mul_of_nonneg_left (hdown y hy) hdm
    nlinarith
  · have hdp0 : φ (κ y + 1) - φ (κ y) = 0 := by
      rw [hone _ hge, hone _ (by omega), sub_self]
    rw [hdp0, zero_mul, zero_sub, neg_nonneg]
    rcases hge.eq_or_lt with hN | hN
    · have hbN' : b (κ y) = 0 := by rw [← hN]; exact hbN
      have hZm0 : Zm = 0 := le_antisymm (by have := hdown y hy; rwa [hbN'] at this) hZm
      rw [hZm0, mul_zero]
    · have : φ (κ y) - φ (κ y - 1) = 0 := by
        rw [hone _ hN.le, hone _ (by omega), sub_self]
      rw [this, zero_mul]

/-- **Upper bound by a birth–death chain.** Let `P` be a stochastic matrix on a finite state space
`X`, `B` a set of states that every state `x ∉ B` reaches (`Pⁿ(x, z) > 0` for some `n` and some
`z ∈ B`), and `κ : X → ℕ` a level that one step changes by at most one: `P(x, y) ≠ 0` implies
`κ y ≤ κ x + 1` and `κ x ≤ κ y + 1`. Let `0 ≤ a i`, `0 ≤ b i` and `a i + b i ≤ 1` for `i ≤ N`,
`a 0 = b 0 = a N = b N = 0`, and `a i > 0` for `0 < i < N`, and let
`φ = BirthDeathChain.fixationProb a b N`. Suppose that at every `x ∉ B` the probability
`Z⁺(x) = ∑_{κ y = κ x + 1} P(x, y)` of raising the level is at most `a (κ x)`, and the probability
`Z⁻(x) = ∑_{κ y + 1 = κ x} P(x, y)` of lowering it is at least `b (κ x)`. Then every `u : X → ℝ`
with `u(x) = ∑_y P(x, y) u(y)` at every `x ∉ B` and `u(z) ≤ φ (κ z)` for every `z ∈ B` satisfies
`u(x) ≤ φ (κ x)` for every state `x`.

Source: E. M. Ferreira and A. G. M. Neves, J. Math. Biol. 81 (2020), 277–314 (arXiv:1811.09552),
Theorem 3, proves this by a coupling for a three-type Moran process, with `κ` its number of
individuals of the first type, `B` its absorbing states and `u` its fixation probability, under
the further condition `b (κ x + 1) ≤ 1 - Z⁺(x)`; the statement without that condition is derived
here, from `Matrix.nonpos_of_subharmonic`. -/
theorem le_fixationProb_comp_of_comparison (hP : P ∈ Matrix.rowStochastic ℝ X) {B : Set X}
    (hB : ∀ x ∉ B, ∃ n, ∃ z ∈ B, 0 < (P ^ n) x z)
    (hle : ∀ i ≤ N, 0 ≤ a i ∧ 0 ≤ b i ∧ a i + b i ≤ 1) (ha0 : a 0 = 0) (hb0 : b 0 = 0)
    (haN : a N = 0) (hbN : b N = 0) (ha : ∀ i, 0 < i → i < N → 0 < a i) {κ : X → ℕ}
    (hκ : ∀ x y, P x y ≠ 0 → κ y ≤ κ x + 1 ∧ κ x ≤ κ y + 1)
    (hup : ∀ x ∉ B, ∑ y with κ y = κ x + 1, P x y ≤ a (κ x))
    (hdown : ∀ x ∉ B, b (κ x) ≤ ∑ y with κ y + 1 = κ x, P x y) {u : X → ℝ}
    (hu : ∀ x ∉ B, u x = ∑ y, P x y * u y) (huB : ∀ z ∈ B, u z ≤ fixationProb a b N (κ z))
    (x : X) : u x ≤ fixationProb a b N (κ x) := by
  set φ := fixationProb a b N
  have hone : ∀ i, N ≤ i → φ i = 1 := fun i hi =>
    fixationProb_of_le_eq_one hle ha0 hb0 haN hbN hi
  have hmono := fixationProb_le_succ_of_up_pos hle ha0 hb0 haN hbN ha
  have key := Matrix.nonpos_of_subharmonic hP hB (d := fun y => u y - φ (κ y)) (fun y hy => ?_)
    (fun z hz => by linarith [huB z hz]) x
  · linarith
  have hexp := Matrix.sum_mul_comp_eq_of_skipFree (Matrix.sum_row_of_mem_rowStochastic hP y)
    (hκ y) φ
  have hZp : 0 ≤ ∑ z with κ z = κ y + 1, P y z :=
    sum_nonneg fun z _ => Matrix.nonneg_of_mem_rowStochastic hP
  have hZm : 0 ≤ ∑ z with κ z + 1 = κ y, P y z :=
    sum_nonneg fun z _ => Matrix.nonneg_of_mem_rowStochastic hP
  set Zp := ∑ z with κ z = κ y + 1, P y z
  set Zm := ∑ z with κ z + 1 = κ y, P y z
  have hsplit : ∑ z, P y z * (u z - φ (κ z)) = ∑ z, P y z * u z - ∑ z, P y z * φ (κ z) := by
    simp only [mul_sub, sum_sub_distrib]
  rw [hsplit, hexp, ← hu y hy]
  -- it remains to show `Δ⁺ Z⁺ - Δ⁻ Z⁻ ≤ 0`
  have hdp := hmono (κ y)
  suffices (φ (κ y + 1) - φ (κ y)) * Zp - (φ (κ y) - φ (κ y - 1)) * Zm ≤ 0 by linarith
  rcases Nat.eq_zero_or_pos (κ y) with h0 | h0
  · have hZm0 : Zm = 0 := by
      simp only [Zm]
      refine sum_eq_zero fun z hz => ?_
      simp only [mem_filter] at hz
      omega
    have ha0' : a (κ y) = 0 := by rw [h0]; exact ha0
    have hZp0 : Zp = 0 := le_antisymm (by have := hup y hy; rwa [ha0'] at this) hZp
    rw [hZm0, hZp0]
    simp
  rcases lt_or_ge (κ y) N with hlt | hge
  · have hbal := up_mul_sub_eq hle ha0 hb0 haN hbN h0 hlt
    have hdm : 0 ≤ φ (κ y) - φ (κ y - 1) := by
      have := hmono (κ y - 1)
      rw [Nat.sub_add_cancel h0] at this
      linarith
    have h1 : (φ (κ y + 1) - φ (κ y)) * Zp ≤ (φ (κ y + 1) - φ (κ y)) * a (κ y) :=
      mul_le_mul_of_nonneg_left (hup y hy) (by linarith)
    have h2 : (φ (κ y) - φ (κ y - 1)) * b (κ y) ≤ (φ (κ y) - φ (κ y - 1)) * Zm :=
      mul_le_mul_of_nonneg_left (hdown y hy) hdm
    nlinarith
  · have hdp0 : φ (κ y + 1) - φ (κ y) = 0 := by
      rw [hone _ hge, hone _ (by omega), sub_self]
    have hdm : 0 ≤ φ (κ y) - φ (κ y - 1) := by
      have := hmono (κ y - 1)
      rw [Nat.sub_add_cancel h0] at this
      linarith
    rw [hdp0, zero_mul, zero_sub, neg_nonpos]
    exact mul_nonneg hdm hZm

end MathlibExt.Probability.BirthDeathChain
