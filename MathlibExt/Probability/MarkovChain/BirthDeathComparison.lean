/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.MarkovChain.AbsorptionProbability
public import MathlibExt.Probability.MarkovChain.BirthDeathAbsorption
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Comparison of a finite Markov chain with a birth–death chain

Let `P` be a stochastic matrix on a finite state space `X` and `κ : X → ℕ` a level that one step
of the chain changes by at most one. At a state `x`, let `Z⁺(x)` and `Z⁻(x)` be the probabilities
that one step raises and lowers the level. A birth–death chain on `{0, …, N}` with up-step
probabilities `a` and down-step probabilities `b` (`BirthDeathChain.prob`), whose endpoints `0`
and `N` absorb, has a fixation probability `φ i`: the probability that the birth–death chain
started at `i` is absorbed at `N` (`BirthDeathChain.fixationProb`). If `a (κ x) ≤ Z⁺(x)` and
`Z⁻(x) ≤ b (κ x)` at every state `x` outside a set `B` that the chain reaches from every state,
and `b i > 0` at the interior states `0 < i < N`, then every solution `u` of the first-step
equations `u(x) = ∑_y P(x, y) u(y)` outside `B` with `φ (κ z) ≤ u(z)` on `B` satisfies
`φ (κ x) ≤ u(x)` at every state; the reverse inequalities give the reverse bound. Neither bound
needs a coupling of the two chains: `φ ∘ κ` is subharmonic (resp. superharmonic) for `P`, and the
maximum principle for subharmonic functions does the rest.

## Main results

* `Matrix.nonpos_of_subharmonic`: the maximum principle for subharmonic functions. For a stochastic
  matrix under which every state outside a set `B` reaches `B` with positive probability, a
  function `d` with `d(x) ≤ ∑_y P(x, y) d(y)` outside `B` and `d ≤ 0` on `B` is nonpositive.
* `BirthDeathChain.matrix`, `BirthDeathChain.IsAbsorbingChain`, `BirthDeathChain.fixationProb`:
  the birth–death chain as a matrix, the conditions that make it a stochastic matrix with absorbing
  endpoints, and its fixation probability at `N`.
* `BirthDeathChain.IsAbsorbingChain.matrix_mem_rowStochastic`: under these conditions the matrix is
  stochastic.
* `BirthDeathChain.IsAbsorbingChain.fixationProb_eq_firstStep`: the fixation probability solves
  the first-step equations at the interior states.
* `BirthDeathChain.IsAbsorbingChain.eq_fixationProb_of_up_pos`: for `N ≠ 0` and positive up-step
  probabilities at the interior states, it is the only solution with the boundary values `0` at
  `0` and `1` at `N`.
* `BirthDeathChain.IsAbsorbingChain.fixationProb_le_succ_of_down_pos`,
  `BirthDeathChain.IsAbsorbingChain.fixationProb_le_succ_of_up_pos`: it increases with the initial
  state when the down-step (resp. up-step) probabilities are positive at the interior states.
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

variable {X : Type*} [Fintype X] [DecidableEq X] {P : Matrix X X ℝ}

/-- **Maximum principle for subharmonic functions of a finite chain.** Let `P` be a stochastic
matrix on a finite state space `X`, and let `B` be a set of states such that every state `x ∉ B`
reaches `B`: there are `n ∈ ℕ` and `b ∈ B` with `Pⁿ(x, b) > 0`. If `d : X → ℝ` satisfies
`d(x) ≤ ∑_y P(x, y) d(y)` at every `x ∉ B`, and `d(b) ≤ 0` for every `b ∈ B`, then `d(x) ≤ 0` for
every state `x`.

Source: D. A. Levin, Y. Peres and E. L. Wilmer, *Markov Chains and Mixing Times*, 2nd ed. (2017),
proof of Proposition 9.1, for harmonic functions of an irreducible chain; the same argument
(`Matrix.nonpos_of_harmonic`) applies to subharmonic functions, as derived here. -/
theorem nonpos_of_subharmonic (hP : P ∈ rowStochastic ℝ X) {B : Set X}
    (hB : ∀ x ∉ B, ∃ n, ∃ b ∈ B, 0 < (P ^ n) x b) {d : X → ℝ}
    (hd : ∀ x ∉ B, d x ≤ ∑ y, P x y * d y) (hdB : ∀ b ∈ B, d b ≤ 0) (x : X) : d x ≤ 0 := by
  by_contra! hx
  obtain ⟨m, -, hm⟩ := exists_max_image univ d ⟨x, mem_univ x⟩
  have hpos : 0 < d m := hx.trans_le (hm x (mem_univ x))
  have hnotB {y : X} (hy : d y = d m) : y ∉ B := fun h => by linarith [hdB y h]
  -- a state at which `d` is maximal passes the maximum to every state it moves to
  have step {y w : X} (hy : d y = d m) (hw : 0 < P y w) : d w = d m := by
    have hnn : ∀ v ∈ univ, 0 ≤ P y v * (d m - d v) := fun v _ =>
      mul_nonneg (nonneg_of_mem_rowStochastic hP) (sub_nonneg.mpr (hm v (mem_univ v)))
    have hle : ∑ v, P y v * (d m - d v) ≤ 0 := by
      have hy' := hd y (hnotB hy)
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, sum_row_of_mem_rowStochastic hP y, one_mul]
      linarith
    have hterm := (sum_eq_zero_iff_of_nonneg hnn).mp (le_antisymm hle (sum_nonneg hnn)) w
      (mem_univ w)
    have := (mul_eq_zero.mp hterm).resolve_left hw.ne'
    linarith
  have reach (n : ℕ) : ∀ w, 0 < (P ^ n) m w → d w = d m := by
    induction n with
    | zero =>
      intro w hw
      rw [pow_zero, Matrix.one_apply] at hw
      split_ifs at hw with h
      · rw [h]
      · exact absurd hw (lt_irrefl 0)
    | succ n ih =>
      intro w hw
      rw [pow_succ, Matrix.mul_apply] at hw
      obtain ⟨y, -, hy⟩ := exists_lt_of_sum_lt (by simpa using hw :
        ∑ _y : X, (0 : ℝ) < ∑ y, (P ^ n) m y * P y w)
      have h1 : 0 < (P ^ n) m y := lt_of_le_of_ne (nonneg_of_mem_rowStochastic (pow_mem hP n))
        fun h => by rw [← h, zero_mul] at hy; exact lt_irrefl 0 hy
      have h2 : 0 < P y w := lt_of_le_of_ne (nonneg_of_mem_rowStochastic hP)
        fun h => by rw [← h, mul_zero] at hy; exact lt_irrefl 0 hy
      exact step (ih y h1) h2
  obtain ⟨n, b, hb, hnb⟩ := hB m (hnotB rfl)
  linarith [reach n b hnb, hdB b hb]

-- Positive probabilities chain together: `P(x, y) > 0` and `Pⁿ(y, z) > 0` give `Pⁿ⁺¹(x, z) > 0`.
theorem pow_succ_apply_pos (hP : P ∈ rowStochastic ℝ X) {x y z : X} {n : ℕ} (h1 : 0 < P x y)
    (h2 : 0 < (P ^ n) y z) : 0 < (P ^ (n + 1)) x z := by
  rw [pow_succ', Matrix.mul_apply]
  exact (mul_pos h1 h2).trans_le (single_le_sum (f := fun w => P x w * (P ^ n) w z)
    (fun w _ => mul_nonneg (nonneg_of_mem_rowStochastic hP)
      (nonneg_of_mem_rowStochastic (pow_mem hP n))) (mem_univ y))

-- One step of a chain that changes a level `κ` by at most one: for every `f : ℕ → ℝ`,
-- `∑_y P(x, y) f(κ y) = f(κ x) + (f(κ x + 1) - f(κ x)) Z⁺(x) - (f(κ x) - f(κ x - 1)) Z⁻(x)`,
-- where `Z⁺(x)` and `Z⁻(x)` are the probabilities that the step raises and lowers the level.
omit [DecidableEq X] in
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

/-- **The transition matrix of a birth–death chain.** On the states `Fin (N + 1)`, the matrix with
entries `BirthDeathChain.prob a b N`: from `i` to `i + 1` with weight `a i`, to `i - 1` with
weight `b i`, from `i` to itself with weight `1 - a i - b i`, and `0` elsewhere (a step that would
leave `{0, …, N}` is dropped).

Source: derived here, the matrix of `BirthDeathChain.prob`. -/
noncomputable def matrix (a b : ℕ → ℝ) (N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.of (prob a b N)

/-- **Birth–death chain with absorbing endpoints.** The conditions on the up-step weights `a` and
the down-step weights `b` that make `BirthDeathChain.matrix a b N` a stochastic matrix whose
endpoints `0` and `N` absorb: `a i ≥ 0`, `b i ≥ 0` and `a i + b i ≤ 1` for `i ≤ N`, no step from
`0` (`a 0 = b 0 = 0`) and no step from `N` (`a N = b N = 0`).

Source: E. M. Ferreira and A. G. M. Neves, J. Math. Biol. 81 (2020), 277–314 (arXiv:1811.09552),
Section 2.1 (birth–death processes, whose endpoints absorb). -/
structure IsAbsorbingChain (a b : ℕ → ℝ) (N : ℕ) : Prop where
  up_nonneg : ∀ i ≤ N, 0 ≤ a i
  down_nonneg : ∀ i ≤ N, 0 ≤ b i
  up_add_down_le_one : ∀ i ≤ N, a i + b i ≤ 1
  up_zero : a 0 = 0
  down_zero : b 0 = 0
  up_last : a N = 0
  down_last : b N = 0

/-- **Fixation probability of a birth–death chain.** For `i ≤ N`, the limit as `n → ∞` of the
entry `(Pⁿ)(i, N)` of the `n`-th power of `P = BirthDeathChain.matrix a b N`, as a limit of Lean's
`limUnder` (which takes a junk value when the limit does not exist); for `i > N`, the value at
`N`. When `BirthDeathChain.IsAbsorbingChain a b N` holds, the limit exists and is the probability
that the chain started at `i` is absorbed at `N` (`Matrix.tendsto_pow_apply_of_absorbing`).

Source: E. M. Ferreira and A. G. M. Neves, J. Math. Biol. 81 (2020), 277–314 (arXiv:1811.09552),
Section 2.1 (`π_i`); D. A. Levin, Y. Peres and E. L. Wilmer, *Markov Chains and Mixing Times*,
2nd ed. (2017), Section 9.2 (absorption probabilities as limits). -/
noncomputable def fixationProb (a b : ℕ → ℝ) (N i : ℕ) : ℝ :=
  limUnder atTop fun n => (matrix a b N ^ n) ⟨min i N, by omega⟩ (Fin.last N)

theorem matrix_apply (i j : Fin (N + 1)) : matrix a b N i j = prob a b N i j := rfl

-- The fixation probability is the value at `N` beyond `N`.
theorem fixationProb_of_le {i : ℕ} (hi : N ≤ i) : fixationProb a b N i = fixationProb a b N N := by
  simp only [fixationProb, min_eq_right hi, min_self]

-- On `{0, …, N}`, the fixation probability is the limit of the entries of the matrix powers.
theorem fixationProb_coe (i : Fin (N + 1)) :
    fixationProb a b N i = limUnder atTop fun n => (matrix a b N ^ n) i (Fin.last N) := by
  have : (⟨min (i : ℕ) N, by omega⟩ : Fin (N + 1)) = i :=
    Fin.ext (min_eq_left (Nat.lt_succ_iff.mp i.isLt))
  simp only [fixationProb, this]

namespace IsAbsorbingChain

variable (h : IsAbsorbingChain a b N)
include h

/-- **A birth–death chain with absorbing endpoints is a stochastic matrix.** If
`BirthDeathChain.IsAbsorbingChain a b N` holds, then `BirthDeathChain.matrix a b N` is a
stochastic matrix.

Source: derived here. -/
theorem matrix_mem_rowStochastic : matrix a b N ∈ Matrix.rowStochastic ℝ (Fin (N + 1)) := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  refine ⟨fun i j => ?_, fun i => ?_⟩
  · have hi : (i : ℕ) ≤ N := Nat.lt_succ_iff.mp i.isLt
    rw [matrix_apply]
    unfold prob
    split_ifs
    · exact h.up_nonneg i hi
    · exact h.down_nonneg i hi
    · linarith [h.up_add_down_le_one i hi]
    · exact le_rfl
  · simp only [matrix_apply]
    by_cases hi0 : (i : ℕ) = 0
    · have : i = 0 := Fin.ext hi0
      subst this
      simp [prob_zero h.up_zero h.down_zero]
    by_cases hiN : (i : ℕ) = N
    · have : i = Fin.last N := Fin.ext hiN
      subst this
      simp [prob_last h.up_last h.down_last]
    have := sum_prob_mul (a := a) (b := b) i (Nat.pos_of_ne_zero hi0)
      (lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt) hiN) (fun _ => 1)
    simpa using this

theorem matrix_zero_zero : matrix a b N 0 0 = 1 := by
  rw [matrix_apply, prob_zero h.up_zero h.down_zero]
  simp

theorem matrix_last_last : matrix a b N (Fin.last N) (Fin.last N) = 1 := by
  rw [matrix_apply, prob_last h.up_last h.down_last]
  simp

-- Boundary values of the fixation probability. If
-- `BirthDeathChain.IsAbsorbingChain a b N` holds, the fixation probability at `N` is `1` from `N`.
theorem fixationProb_self : fixationProb a b N N = 1 := by
  have := fixationProb_coe (a := a) (b := b) (Fin.last N)
  rw [Fin.val_last] at this
  rw [this]
  exact Matrix.limUnder_pow_apply_self_of_absorbing h.matrix_mem_rowStochastic h.matrix_last_last

-- From `0`, the fixation probability at `N ≠ 0` is `0`.
theorem fixationProb_zero (hN : N ≠ 0) : fixationProb a b N 0 = 0 := by
  have := fixationProb_coe (a := a) (b := b) (0 : Fin (N + 1))
  rw [Fin.val_zero] at this
  rw [this]
  refine Matrix.limUnder_pow_apply_eq_zero_of_absorbing h.matrix_mem_rowStochastic
    h.matrix_zero_zero fun h0 => hN ?_
  simpa using (congrArg Fin.val h0).symm

/-- **First-step equations of the fixation probability.** If
`BirthDeathChain.IsAbsorbingChain a b N` holds, then `φ = BirthDeathChain.fixationProb a b N`
satisfies `φ i = a i φ (i + 1) + b i φ (i - 1) + (1 - a i - b i) φ i` at every interior state
`0 < i < N`.

Source: derived here, from `Matrix.limUnder_pow_apply_eq_sum_of_absorbing`. -/
theorem fixationProb_eq_firstStep {i : ℕ} (hi0 : 0 < i) (hiN : i < N) :
    fixationProb a b N i = a i * fixationProb a b N (i + 1) + b i * fixationProb a b N (i - 1) +
      (1 - a i - b i) * fixationProb a b N i := by
  have hstep := Matrix.limUnder_pow_apply_eq_sum_of_absorbing h.matrix_mem_rowStochastic
    h.matrix_last_last (⟨i, by omega⟩ : Fin (N + 1))
  have hsum := sum_prob_mul (a := a) (b := b) (⟨i, by omega⟩ : Fin (N + 1)) hi0 hiN
    (fixationProb a b N)
  simp only [← fixationProb_coe, matrix_apply] at hstep
  exact hstep.trans hsum

-- The fixation probability equals `1` from `N` onwards.
theorem fixationProb_of_le_eq_one {i : ℕ} (hi : N ≤ i) : fixationProb a b N i = 1 := by
  rw [fixationProb_of_le hi, h.fixationProb_self]

-- The first-step equation as a balance of increments at an interior state.
theorem up_mul_sub_eq {i : ℕ} (hi0 : 0 < i) (hiN : i < N) :
    a i * (fixationProb a b N (i + 1) - fixationProb a b N i) =
      b i * (fixationProb a b N i - fixationProb a b N (i - 1)) := by
  have := h.fixationProb_eq_firstStep hi0 hiN
  linarith

-- Telescoping: the increments of the fixation probability over `{0, …, N}` add up to `1`.
private theorem sum_increments (hN : N ≠ 0) :
    ∑ i ∈ range N, (fixationProb a b N (i + 1) - fixationProb a b N i) = 1 := by
  rw [sum_range_sub (fun i => fixationProb a b N i), h.fixationProb_self, h.fixationProb_zero hN,
    sub_zero]

/-- **Monotonicity of the fixation probability, from positive down-steps.** If
`BirthDeathChain.IsAbsorbingChain a b N` holds and `b i > 0` at every interior state `0 < i < N`,
then `φ i ≤ φ (i + 1)` for every `i`, where `φ = BirthDeathChain.fixationProb a b N`.

Source: derived here: the first-step equations give
`φ i - φ (i - 1) = (a i / b i)(φ (i + 1) - φ i)`, so all increments have the sign of the last one,
and they add up to `φ N - φ 0 = 1`. -/
theorem fixationProb_le_succ_of_down_pos (hb : ∀ i, 0 < i → i < N → 0 < b i) (i : ℕ) :
    fixationProb a b N i ≤ fixationProb a b N (i + 1) := by
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    rw [h.fixationProb_of_le_eq_one (Nat.zero_le i),
      h.fixationProb_of_le_eq_one (Nat.zero_le (i + 1))]
  by_cases hiN : N ≤ i
  · rw [h.fixationProb_of_le_eq_one hiN, h.fixationProb_of_le_eq_one (by omega)]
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
      have hbal := h.up_mul_sub_eq hj0 hjN
      have hbj := hb j hj0 hjN
      have haj := h.up_nonneg j hjN.le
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
    have := sum_increments h hN.ne'
    have := sum_nonpos hall
    linarith
  have := (hprop (N - 1 - i) (by omega)).1 hlast
  rw [show N - 1 - (N - 1 - i) = i by omega] at this
  linarith

/-- **Monotonicity of the fixation probability, from positive up-steps.** If
`BirthDeathChain.IsAbsorbingChain a b N` holds and `a i > 0` at every interior state `0 < i < N`,
then `φ i ≤ φ (i + 1)` for every `i`, where `φ = BirthDeathChain.fixationProb a b N`.

Source: derived here: the first-step equations give
`φ (i + 1) - φ i = (b i / a i)(φ i - φ (i - 1))`, so all increments have the sign of the first one,
and they add up to `φ N - φ 0 = 1`. -/
theorem fixationProb_le_succ_of_up_pos (ha : ∀ i, 0 < i → i < N → 0 < a i) (i : ℕ) :
    fixationProb a b N i ≤ fixationProb a b N (i + 1) := by
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    rw [h.fixationProb_of_le_eq_one (Nat.zero_le i),
      h.fixationProb_of_le_eq_one (Nat.zero_le (i + 1))]
  by_cases hiN : N ≤ i
  · rw [h.fixationProb_of_le_eq_one hiN, h.fixationProb_of_le_eq_one (by omega)]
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
      have hbal := h.up_mul_sub_eq hk0 hk
      have hak := ha (k + 1) hk0 hk
      have hbk := h.down_nonneg (k + 1) hk.le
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
    have := sum_increments h hN.ne'
    have := sum_nonpos hall
    linarith
  linarith [(hprop i (by omega)).1 hfirst]

/-- **Uniqueness of the fixation probability of a birth–death chain.** If
`BirthDeathChain.IsAbsorbingChain a b N` holds, `N ≠ 0` and `a i > 0` at every interior state
`0 < i < N`, then every `ψ : ℕ → ℝ` with `ψ 0 = 0`, `ψ N = 1` and
`ψ i = a i ψ (i + 1) + b i ψ (i - 1) + (1 - a i - b i) ψ i` at every interior state equals
`BirthDeathChain.fixationProb a b N` on `{0, …, N}`.

Source: derived here, from `Matrix.limUnder_pow_apply_eq_of_harmonic`: every interior state
reaches `N` by up-steps. -/
theorem eq_fixationProb_of_up_pos (hN : N ≠ 0) (ha : ∀ i, 0 < i → i < N → 0 < a i)
    {ψ : ℕ → ℝ} (h0 : ψ 0 = 0) (h1 : ψ N = 1)
    (hψ : ∀ i, 0 < i → i < N → ψ i = a i * ψ (i + 1) + b i * ψ (i - 1) + (1 - a i - b i) * ψ i)
    {i : ℕ} (hi : i ≤ N) : ψ i = fixationProb a b N i := by
  classical
  have hP := h.matrix_mem_rowStochastic
  set B : Set (Fin (N + 1)) := {0, Fin.last N}
  have h0last : (0 : Fin (N + 1)) ≠ Fin.last N := fun h0 => hN (by
    simpa using (congrArg Fin.val h0).symm)
  -- every interior state reaches `N` by up-steps
  have hreach : ∀ d x (_ : 0 < x) (hxd : x + d = N), ∃ n, 0 < (matrix a b N ^ n)
      ⟨x, by omega⟩ (Fin.last N) := by
    intro d
    induction d with
    | zero =>
      intro x _ hx
      refine ⟨0, ?_⟩
      have : (⟨x, by omega⟩ : Fin (N + 1)) = Fin.last N := Fin.ext (by simpa using hx)
      rw [this, pow_zero, Matrix.one_apply_eq]
      exact one_pos
    | succ d ih =>
      intro x hx0 hx
      obtain ⟨n, hn⟩ := ih (x + 1) (by omega) (by omega)
      refine ⟨n + 1, Matrix.pow_succ_apply_pos hP ?_ hn⟩
      rw [matrix_apply]
      simp only [prob, ite_true]
      exact ha x hx0 (by omega)
  have hB : ∀ x ∉ B, ∃ n, ∃ z ∈ B, 0 < (matrix a b N ^ n) x z := by
    intro x hx
    have hx0 : (x : ℕ) ≠ 0 := fun h' => hx (by simp [B, Fin.ext_iff, h'])
    have hxN : (x : ℕ) ≠ N := fun h' => hx (by simp [B, Fin.ext_iff, h'])
    obtain ⟨n, hn⟩ := hreach (N - x) x (Nat.pos_of_ne_zero hx0) (by omega)
    exact ⟨n, Fin.last N, by simp [B], by simpa using hn⟩
  have habs : ∀ z ∈ B, matrix a b N z z = 1 := by
    intro z hz
    rcases hz with rfl | rfl
    · exact h.matrix_zero_zero
    · exact h.matrix_last_last
  have hharm : ∀ x ∉ B, ψ x = ∑ y, matrix a b N x y * ψ y := by
    intro x hx
    have hx0 : (x : ℕ) ≠ 0 := fun h' => hx (by simp [B, Fin.ext_iff, h'])
    have hxN : (x : ℕ) ≠ N := fun h' => hx (by simp [B, Fin.ext_iff, h'])
    simp only [matrix_apply]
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

end IsAbsorbingChain

variable {X : Type*} [Fintype X] [DecidableEq X] {P : Matrix X X ℝ}

/-- **Lower bound by a birth–death chain.** Let `P` be a stochastic matrix on a finite state space
`X`, `B` a set of states that every state `x ∉ B` reaches (`Pⁿ(x, z) > 0` for some `n` and some
`z ∈ B`), and `κ : X → ℕ` a level that one step changes by at most one: `P(x, y) ≠ 0` implies
`κ y ≤ κ x + 1` and `κ x ≤ κ y + 1`. Let `a`, `b` satisfy
`BirthDeathChain.IsAbsorbingChain a b N`, with `b i > 0` for `0 < i < N`, and let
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
    (hB : ∀ x ∉ B, ∃ n, ∃ z ∈ B, 0 < (P ^ n) x z) (h : IsAbsorbingChain a b N)
    (hb : ∀ i, 0 < i → i < N → 0 < b i) {κ : X → ℕ}
    (hκ : ∀ x y, P x y ≠ 0 → κ y ≤ κ x + 1 ∧ κ x ≤ κ y + 1)
    (hup : ∀ x ∉ B, a (κ x) ≤ ∑ y with κ y = κ x + 1, P x y)
    (hdown : ∀ x ∉ B, ∑ y with κ y + 1 = κ x, P x y ≤ b (κ x)) {u : X → ℝ}
    (hu : ∀ x ∉ B, u x = ∑ y, P x y * u y) (huB : ∀ z ∈ B, fixationProb a b N (κ z) ≤ u z)
    (x : X) : fixationProb a b N (κ x) ≤ u x := by
  set φ := fixationProb a b N
  have hone : ∀ i, N ≤ i → φ i = 1 := fun i hi => h.fixationProb_of_le_eq_one hi
  have hmono := h.fixationProb_le_succ_of_down_pos hb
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
  · have hbal := h.up_mul_sub_eq h0 hlt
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
    · have hb0 : b (κ y) = 0 := by rw [← hN]; exact h.down_last
      have hZm0 : Zm = 0 := le_antisymm (by have := hdown y hy; rwa [hb0] at this) hZm
      rw [hZm0, mul_zero]
    · have : φ (κ y) - φ (κ y - 1) = 0 := by
        rw [hone _ hN.le, hone _ (by omega), sub_self]
      rw [this, zero_mul]

/-- **Upper bound by a birth–death chain.** Let `P` be a stochastic matrix on a finite state space
`X`, `B` a set of states that every state `x ∉ B` reaches (`Pⁿ(x, z) > 0` for some `n` and some
`z ∈ B`), and `κ : X → ℕ` a level that one step changes by at most one: `P(x, y) ≠ 0` implies
`κ y ≤ κ x + 1` and `κ x ≤ κ y + 1`. Let `a`, `b` satisfy
`BirthDeathChain.IsAbsorbingChain a b N`, with `a i > 0` for `0 < i < N`, and let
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
    (hB : ∀ x ∉ B, ∃ n, ∃ z ∈ B, 0 < (P ^ n) x z) (h : IsAbsorbingChain a b N)
    (ha : ∀ i, 0 < i → i < N → 0 < a i) {κ : X → ℕ}
    (hκ : ∀ x y, P x y ≠ 0 → κ y ≤ κ x + 1 ∧ κ x ≤ κ y + 1)
    (hup : ∀ x ∉ B, ∑ y with κ y = κ x + 1, P x y ≤ a (κ x))
    (hdown : ∀ x ∉ B, b (κ x) ≤ ∑ y with κ y + 1 = κ x, P x y) {u : X → ℝ}
    (hu : ∀ x ∉ B, u x = ∑ y, P x y * u y) (huB : ∀ z ∈ B, u z ≤ fixationProb a b N (κ z))
    (x : X) : u x ≤ fixationProb a b N (κ x) := by
  set φ := fixationProb a b N
  have hone : ∀ i, N ≤ i → φ i = 1 := fun i hi => h.fixationProb_of_le_eq_one hi
  have hmono := h.fixationProb_le_succ_of_up_pos ha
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
    have ha0 : a (κ y) = 0 := by rw [h0]; exact h.up_zero
    have hZp0 : Zp = 0 := le_antisymm (by have := hup y hy; rwa [ha0] at this) hZp
    rw [hZm0, hZp0]
    simp
  rcases lt_or_ge (κ y) N with hlt | hge
  · have hbal := h.up_mul_sub_eq h0 hlt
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
