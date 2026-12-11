/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.Linarith

/-!
# Absorption probabilities of a finite Markov chain

Let `P` be a stochastic matrix on a finite state space `X` (`P ∈ Matrix.rowStochastic ℝ X`), so
that `Pⁿ(x, y)` is the probability that the chain started at `x` is at `y` after `n` steps. A
state `z` is absorbing when `P(z, z) = 1`. The chain started at `x` has then been absorbed at `z`
by step `n` exactly when it is at `z` at step `n`, so `Pⁿ(x, z)` increases with `n`, and its limit
`h(x) = limUnder atTop fun n => Pⁿ(x, z)` is the probability that the chain started at `x` is
absorbed at `z`.

## Main results

* `Matrix.tendsto_pow_apply_of_absorbing`: for a stochastic matrix `P` and an absorbing state
  `z`, `Pⁿ(x, z)` converges to `h(x)` as `n → ∞`.
* `Matrix.limUnder_pow_apply_eq_sum_of_absorbing`: for a stochastic matrix and an absorbing state
  `z`, `h` solves the first-step equations `h(x) = ∑_y P(x, y) h(y)` at every state `x`.
* `Matrix.pow_apply_of_absorbing`: for a stochastic matrix, the chain started at an absorbing
  state `z` stays there: `Pⁿ(z, y)` is `1` for `y = z` and `0` otherwise.
* `Matrix.nonpos_of_subharmonic`: the maximum principle for subharmonic functions. For a
  stochastic matrix under which every state outside a set `B` reaches `B` with positive
  probability, a function `d` with `d(x) ≤ ∑_y P(x, y) d(y)` outside `B` that is nonpositive on `B`
  is nonpositive everywhere.
* `Matrix.nonpos_of_harmonic`: the maximum principle. For a stochastic matrix under which every
  state outside a set `B` reaches `B` with positive probability, a function that solves the
  first-step equations outside `B` and is nonpositive on `B` is nonpositive everywhere.
* `Matrix.limUnder_pow_apply_eq_of_harmonic`: for a stochastic matrix, a set `B` of absorbing
  states that every state outside `B` reaches with positive probability, and `z ∈ B`, the
  absorption probability `h` at `z` is the only function that solves the first-step equations
  outside `B`, takes the value `1` at `z` and vanishes on the rest of `B`.

Supporting results, for a stochastic matrix and an absorbing state `z`: `Matrix.apply_of_absorbing`
(the row of `z` is the indicator of `z`), `Matrix.monotone_pow_apply_of_absorbing` (`Pⁿ(x, z)`
increases with `n`), `Matrix.limUnder_pow_apply_nonneg` and `Matrix.limUnder_pow_apply_le_one`
(`0 ≤ h(x) ≤ 1`), `Matrix.limUnder_pow_apply_self_of_absorbing` (`h(z) = 1`) and
`Matrix.limUnder_pow_apply_eq_zero_of_absorbing` (`h(w) = 0` at every absorbing state `w ≠ z`);
and, under the hypotheses of the maximum principle, `Matrix.eq_of_harmonic`: two solutions of the
first-step equations outside `B` that agree on `B` agree everywhere.

## References

* D. A. Levin, Y. Peres and E. L. Wilmer, *Markov Chains and Mixing Times*, 2nd ed., American
  Mathematical Society (2017), Section 9.2, Proposition 9.1 and its proof.
-/

@[expose] public section

open Finset Filter Topology

namespace Matrix

variable {X : Type*} [Fintype X] [DecidableEq X]

/-! ### Absorbing states -/

section Absorbing

variable {P : Matrix X X ℝ}

-- For a stochastic matrix, the row of an absorbing state `z` is the indicator of `z`.
theorem apply_of_absorbing (hP : P ∈ rowStochastic ℝ X) {z : X} (hz : P z z = 1) (y : X) :
    P z y = if y = z then 1 else 0 := by
  split_ifs with hy
  · rw [hy, hz]
  · have hrest : ∑ w ∈ univ.erase z, P z w = 0 := by
      have hrow := sum_row_of_mem_rowStochastic hP z
      rw [← add_sum_erase _ _ (mem_univ z), hz] at hrow
      linarith
    exact (sum_eq_zero_iff_of_nonneg fun w _ => nonneg_of_mem_rowStochastic hP).mp hrest y
      (mem_erase.mpr ⟨hy, mem_univ y⟩)

/-- **A finite chain started at an absorbing state stays there.** Let `P` be a stochastic matrix
on a finite state space `X` and `z` an absorbing state, `P(z, z) = 1`. Then for every `n ∈ ℕ` and
every state `y`, `Pⁿ(z, y) = 1` if `y = z` and `Pⁿ(z, y) = 0` otherwise.

Source: derived here, by induction on `n`. -/
theorem pow_apply_of_absorbing (hP : P ∈ rowStochastic ℝ X) {z : X} (hz : P z z = 1) (n : ℕ)
    (y : X) : (P ^ n) z y = if y = z then 1 else 0 := by
  induction n with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    by_cases hy : y = z
    · simp [hy]
    · simp [hy, Ne.symm hy]
  | succ n ih =>
    rw [pow_succ', Matrix.mul_apply, sum_eq_single z (fun w _ hw => by
      rw [apply_of_absorbing hP hz w]; simp [hw]) (fun h => absurd (mem_univ z) h), hz,
      one_mul, ih]

-- For a stochastic matrix and an absorbing state `z`, `Pⁿ(x, z)` increases with `n`.
theorem monotone_pow_apply_of_absorbing (hP : P ∈ rowStochastic ℝ X) {z : X} (hz : P z z = 1)
    (x : X) : Monotone fun n => (P ^ n) x z := by
  refine monotone_nat_of_le_succ fun n => ?_
  rw [pow_succ, Matrix.mul_apply]
  calc (P ^ n) x z = (P ^ n) x z * P z z := by rw [hz, mul_one]
    _ ≤ ∑ y, (P ^ n) x y * P y z :=
      single_le_sum (f := fun y => (P ^ n) x y * P y z)
        (fun y _ => mul_nonneg (nonneg_of_mem_rowStochastic (pow_mem hP n))
          (nonneg_of_mem_rowStochastic hP)) (mem_univ z)

/-- **Absorption probabilities of a finite chain are limits.** Let `P` be a stochastic matrix on a
finite state space `X` and `z` an absorbing state, `P(z, z) = 1`. Then for every state `x`, the
entry `Pⁿ(x, z)` converges as `n → ∞` to `limUnder atTop fun n => Pⁿ(x, z)`.

Source: derived here, by monotone convergence: `Pⁿ(x, z)` increases with `n` and is at most `1`.
-/
theorem tendsto_pow_apply_of_absorbing (hP : P ∈ rowStochastic ℝ X) {z : X} (hz : P z z = 1)
    (x : X) :
    Tendsto (fun n => (P ^ n) x z) atTop (𝓝 (limUnder atTop fun n => (P ^ n) x z)) := by
  have h := tendsto_atTop_ciSup (monotone_pow_apply_of_absorbing hP hz x)
    ⟨1, by rintro _ ⟨n, rfl⟩; exact le_one_of_mem_rowStochastic (pow_mem hP n)⟩
  rwa [h.limUnder_eq]

-- For a stochastic matrix and an absorbing state `z`, the limit of `Pⁿ(x, z)` lies in `[0, 1]`.
theorem limUnder_pow_apply_nonneg (hP : P ∈ rowStochastic ℝ X) {z : X} (hz : P z z = 1)
    (x : X) : 0 ≤ limUnder atTop fun n => (P ^ n) x z :=
  ge_of_tendsto' (tendsto_pow_apply_of_absorbing hP hz x) fun n =>
    nonneg_of_mem_rowStochastic (pow_mem hP n)

theorem limUnder_pow_apply_le_one (hP : P ∈ rowStochastic ℝ X) {z : X} (hz : P z z = 1)
    (x : X) : (limUnder atTop fun n => (P ^ n) x z) ≤ 1 :=
  le_of_tendsto' (tendsto_pow_apply_of_absorbing hP hz x) fun n =>
    le_one_of_mem_rowStochastic (pow_mem hP n)

/-- **First-step equations of the absorption probabilities of a finite chain.** Let `P` be a
stochastic matrix on a finite state space `X` and `z` an absorbing state, `P(z, z) = 1`, and let
`h(x) = limUnder atTop fun n => Pⁿ(x, z)`. Then `h(x) = ∑_y P(x, y) h(y)` for every state `x`.

Source: derived here, from `Pⁿ⁺¹(x, z) = ∑_y P(x, y) Pⁿ(y, z)`. -/
theorem limUnder_pow_apply_eq_sum_of_absorbing (hP : P ∈ rowStochastic ℝ X) {z : X}
    (hz : P z z = 1) (x : X) :
    (limUnder atTop fun n => (P ^ n) x z) =
      ∑ y, P x y * limUnder atTop fun n => (P ^ n) y z := by
  have h1 := (tendsto_pow_apply_of_absorbing hP hz x).comp (tendsto_add_atTop_nat 1)
  have h2 : Tendsto (fun n => (P ^ (n + 1)) x z) atTop
      (𝓝 (∑ y, P x y * limUnder atTop fun n => (P ^ n) y z)) := by
    simp_rw [pow_succ', Matrix.mul_apply]
    exact tendsto_finsetSum _ fun y _ => (tendsto_pow_apply_of_absorbing hP hz y).const_mul _
  exact tendsto_nhds_unique h1 h2

-- For a stochastic matrix, the absorption probability at an absorbing state `z` is `1` from `z`
-- and `0` from every other absorbing state.
theorem limUnder_pow_apply_self_of_absorbing (hP : P ∈ rowStochastic ℝ X) {z : X}
    (hz : P z z = 1) : (limUnder atTop fun n => (P ^ n) z z) = 1 := by
  have h : (fun n => (P ^ n) z z) = fun _ => 1 :=
    funext fun n => by simp [pow_apply_of_absorbing hP hz]
  rw [h]
  exact tendsto_const_nhds.limUnder_eq

theorem limUnder_pow_apply_eq_zero_of_absorbing (hP : P ∈ rowStochastic ℝ X) {w z : X}
    (hw : P w w = 1) (hwz : w ≠ z) : (limUnder atTop fun n => (P ^ n) w z) = 0 := by
  have h : (fun n => (P ^ n) w z) = fun _ => 0 :=
    funext fun n => by simp [pow_apply_of_absorbing hP hw, Ne.symm hwz]
  rw [h]
  exact tendsto_const_nhds.limUnder_eq

end Absorbing

/-! ### The maximum principle -/

section Harmonic

variable {P : Matrix X X ℝ}

/-- **Maximum principle for subharmonic functions of a finite Markov chain.** Let `P` be a
stochastic matrix on a finite state space `X`, and let `B` be a set of states such that every state
`x ∉ B` reaches `B`: there are `n ∈ ℕ` and `b ∈ B` with `Pⁿ(x, b) > 0`. If `d : X → ℝ` satisfies
`d(x) ≤ ∑_y P(x, y) d(y)` at every `x ∉ B`, and `d(b) ≤ 0` for every `b ∈ B`, then `d(x) ≤ 0` for
every state `x`.

Source: D. A. Levin, Y. Peres and E. L. Wilmer, *Markov Chains and Mixing Times*, 2nd ed. (2017),
proof of Proposition 9.1, for harmonic functions of an irreducible chain that vanish on `B`; the
same argument gives the statement here, derived here. -/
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

/-- **Maximum principle for a finite Markov chain.** Let `P` be a stochastic matrix on a finite
state space `X`, and let `B` be a set of states such that every state `x ∉ B` reaches `B`: there
are `n ∈ ℕ` and `b ∈ B` with `Pⁿ(x, b) > 0`. If `d : X → ℝ` satisfies the first-step equations
`d(x) = ∑_y P(x, y) d(y)` at every `x ∉ B`, and `d(b) ≤ 0` for every `b ∈ B`, then `d(x) ≤ 0` for
every state `x`.

Source: D. A. Levin, Y. Peres and E. L. Wilmer, *Markov Chains and Mixing Times*, 2nd ed. (2017),
proof of Proposition 9.1, for an irreducible chain and a function that vanishes on `B`; here the
hypothesis that every state outside `B` reaches `B` replaces irreducibility, and the same argument
allows any function that is nonpositive on `B`. -/
theorem nonpos_of_harmonic (hP : P ∈ rowStochastic ℝ X) {B : Set X}
    (hB : ∀ x ∉ B, ∃ n, ∃ b ∈ B, 0 < (P ^ n) x b) {d : X → ℝ}
    (hd : ∀ x ∉ B, d x = ∑ y, P x y * d y) (hdB : ∀ b ∈ B, d b ≤ 0) (x : X) : d x ≤ 0 :=
  nonpos_of_subharmonic hP hB (fun x hx => (hd x hx).le) hdB x

-- Uniqueness: for a stochastic matrix under which every state outside `B` reaches `B`, two
-- solutions of the first-step equations outside `B` that agree on `B` agree everywhere.
theorem eq_of_harmonic (hP : P ∈ rowStochastic ℝ X) {B : Set X}
    (hB : ∀ x ∉ B, ∃ n, ∃ b ∈ B, 0 < (P ^ n) x b) {f g : X → ℝ}
    (hf : ∀ x ∉ B, f x = ∑ y, P x y * f y) (hg : ∀ x ∉ B, g x = ∑ y, P x y * g y)
    (hfg : ∀ b ∈ B, f b = g b) (x : X) : f x = g x := by
  have h₁ := nonpos_of_harmonic hP hB (d := fun y => f y - g y)
    (fun y hy => by simp only [mul_sub, sum_sub_distrib]; rw [← hf y hy, ← hg y hy])
    (fun b hb => by simp [hfg b hb]) x
  have h₂ := nonpos_of_harmonic hP hB (d := fun y => g y - f y)
    (fun y hy => by simp only [mul_sub, sum_sub_distrib]; rw [← hf y hy, ← hg y hy])
    (fun b hb => by simp [hfg b hb]) x
  linarith

/-- **Absorption probabilities of a finite chain solve a boundary-value problem.** Let `P` be a
stochastic matrix on a finite state space `X` and `B` a set of absorbing states, `P(b, b) = 1` for
`b ∈ B`, such that every state `x ∉ B` reaches `B`: `Pⁿ(x, b) > 0` for some `n ∈ ℕ` and some
`b ∈ B`. Let `z ∈ B`, and let `φ : X → ℝ` satisfy the first-step equations
`φ(x) = ∑_y P(x, y) φ(y)` at every `x ∉ B`, with `φ(z) = 1` and `φ(b) = 0` for every `b ∈ B` other
than `z`. Then `φ(x) = limUnder atTop fun n => Pⁿ(x, z)` for every state `x`: `φ(x)` is the
probability that the chain started at `x` is absorbed at `z`.

Source: D. A. Levin, Y. Peres and E. L. Wilmer, *Markov Chains and Mixing Times*, 2nd ed. (2017),
Proposition 9.1, for an irreducible chain and boundary values given by the indicator of `z`; the
statement here, with the hypothesis that every state outside `B` reaches `B`, is derived here. -/
theorem limUnder_pow_apply_eq_of_harmonic (hP : P ∈ rowStochastic ℝ X) {B : Set X}
    (habs : ∀ b ∈ B, P b b = 1) (hB : ∀ x ∉ B, ∃ n, ∃ b ∈ B, 0 < (P ^ n) x b) {z : X}
    (hz : z ∈ B) {φ : X → ℝ} (hφ : ∀ x ∉ B, φ x = ∑ y, P x y * φ y) (hφz : φ z = 1)
    (hφB : ∀ b ∈ B, b ≠ z → φ b = 0) (x : X) :
    (limUnder atTop fun n => (P ^ n) x z) = φ x := by
  refine eq_of_harmonic hP hB (f := fun y => limUnder atTop fun n => (P ^ n) y z)
    (fun y _ => limUnder_pow_apply_eq_sum_of_absorbing hP (habs z hz) y) hφ (fun b hb => ?_) x
  by_cases hbz : b = z
  · subst hbz
    rw [limUnder_pow_apply_self_of_absorbing hP (habs b hb), hφz]
  · rw [limUnder_pow_apply_eq_zero_of_absorbing hP (habs b hb) hbz, hφB b hb hbz]

end Harmonic

end Matrix
