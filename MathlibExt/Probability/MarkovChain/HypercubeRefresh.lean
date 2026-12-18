/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.MarkovMixing
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Data.Fintype.Pi
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.InformationTheory.Hamming
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Mixing of the lazy random walk on the hypercube

At each step a uniform coordinate is overwritten with an independent fair bit. Using the same
coordinate and bit for two walks removes any disagreement at that coordinate and creates none.

Source: D. A. Levin and Y. Peres, *Markov Chains and Mixing Times*, second edition (2017),
Proposition 2.4, §§2.3 and 5.3.1.
-/

@[expose] public section

open Finset Matrix
open MathlibExt.Probability.MarkovMixing (tvDist tvRow)
open scoped BigOperators

namespace MathlibExt.Probability.HypercubeRefresh

variable {n : ℕ}

/-- The transition matrix of the fair-bit refresh walk on the `n`-dimensional Boolean cube:
$P(x, y) = \frac{1}{2n} \cdot \#\{(i, b) : x \text{ with coordinate } i \text{ set to } b
\text{ equals } y\}$, so $P(x, x) = 1/2$, $P(x, y) = 1/(2n)$ for Hamming neighbours and $0$
otherwise, and the zero matrix when $n = 0$. -/
noncomputable def transition (n : ℕ) : Matrix (Fin n → Bool) (Fin n → Bool) ℝ :=
  fun x y ↦ 𝔼 a : Fin n × Bool, if Function.update x a.1 a.2 = y then 1 else 0

/-- **One-step expectation in the cube refresh walk.** The row average of $f$ equals
the average after overwriting one uniformly chosen coordinate by a fair bit. Both sides
are zero when there are no coordinates.

Source: Levin and Peres, *Markov Chains and Mixing Times*, 2nd ed.,
[§13.5, Example 13.32, p. 193](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=209). -/
theorem apply_row (x : Fin n → Bool) (f : (Fin n → Bool) → ℝ) :
    ∑ y, transition n x y * f y = 𝔼 a : Fin n × Bool, f (Function.update x a.1 a.2) := by
  simp only [transition, Finset.expect_mul, ← Finset.expect_sum_comm, ite_mul, one_mul, zero_mul]
  simp

/-- For $0 < n$, the coordinate refresh has nonnegative transition probabilities and rows of mass
one. -/
theorem transition_stochastic (hn : 0 < n) : transition n ∈ rowStochastic ℝ (Fin n → Bool) := by
  have : NeZero n := ⟨hn.ne'⟩
  refine mem_rowStochastic_iff_sum.mpr ⟨fun x y ↦ Finset.expect_nonneg (fun a _ ↦ ?_), ?_⟩
  · split <;> norm_num
  · intro x
    simpa [Fintype.expect_const] using apply_row x (fun _ ↦ 1)

private theorem sum_bit (x y : Fin n → Bool) (i : Fin n) :
    (∑ b : Bool, if Function.update x i b = y then (1 : ℝ) else 0) =
      if ∀ j ≠ i, x j = y j then 1 else 0 := by
  by_cases h : ∀ j ≠ i, x j = y j
  · rw [ite_eq_left h]
    convert Fintype.sum_ite_eq' (y i) (fun _ ↦ (1 : ℝ)) using 1
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    by_cases hb : b = y i
    · rw [ite_eq_left (Function.update_eq_iff.mpr ⟨hb, h⟩), ite_eq_left hb]
    · rw [ite_eq_right (fun he ↦ hb (Function.update_eq_iff.mp he).1), ite_eq_right hb]
  · rw [ite_eq_right h]
    exact Finset.sum_eq_zero fun b _ ↦ ite_eq_right (fun he ↦ h (Function.update_eq_iff.mp he).2)

private theorem transition_symm (x y : Fin n → Bool) : transition n x y = transition n y x := by
  simp only [transition, Fintype.expect_eq_sum_div_card, Fintype.sum_prod_type, sum_bit]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by simp_rw [eq_comm (a := x _) (b := y _)]

/-- With uniform mass `1 / 2^n` at each vertex, the refresh walk satisfies detailed balance. -/
theorem uniform_detailedBalance (x y : Fin n → Bool) :
    (1 / (2 : ℝ) ^ n) * transition n x y = (1 / (2 : ℝ) ^ n) * transition n y x := by
  rw [transition_symm x y]

private theorem tv_average {A S : Type*} [Fintype A] [Fintype S] (p q : A → S → ℝ) :
    tvDist (fun y ↦ 𝔼 a, p a y) (fun y ↦ 𝔼 a, q a y) ≤ 𝔼 a, tvDist (p a) (q a) := by
  unfold tvDist
  simp only [← Finset.expect_sub_distrib, ← Finset.mul_expect, Finset.expect_sum_comm]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ ↦ Finset.abs_expect_le _ _)
    (by norm_num)

private theorem pow_succ_row (x y : Fin n → Bool) (t : ℕ) :
    (transition n ^ (t + 1)) x y =
      𝔼 a : Fin n × Bool, (transition n ^ t) (Function.update x a.1 a.2) y := by
  rw [pow_succ', Matrix.mul_apply]
  exact apply_row x _

private theorem hamming_sum (x y : Fin n → Bool) :
    (hammingDist x y : ℝ) = ∑ j, if x j ≠ y j then (1 : ℝ) else 0 := by
  simpa only [hammingDist] using
    (Finset.sum_boole (R := ℝ) (fun j ↦ x j ≠ y j) Finset.univ).symm

private theorem avg_updated (hn : 0 < n) (x y : Fin n → Bool) :
    (𝔼 a : Fin n × Bool,
      (hammingDist (Function.update x a.1 a.2) (Function.update y a.1 a.2) : ℝ)) =
      (1 - 1 / n) * hammingDist x y := by
  have h0 : (n : ℝ) ≠ 0 := by positivity
  simp only [hamming_sum, Finset.expect_sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h (a : Fin n × Bool) :
      (if Function.update x a.1 a.2 j ≠ Function.update y a.1 a.2 j then (1 : ℝ) else 0) =
        (if a.1 = j then 0 else if x j ≠ y j then 1 else 0) := by
    by_cases e : a.1 = j
    · simp [e]
    · simp [e, Function.update_of_ne (Ne.symm e)]
  simp_rw [h]
  rw [Fintype.expect_eq_sum_div_card, Fintype.sum_prod_type]
  by_cases d : x j = y j
  · simp [d]
  · suffices ((n - 1 : ℕ) : ℝ) * 2 / ((n : ℝ) * 2) = 1 - (n : ℝ)⁻¹ by
      simpa [d, Finset.sum_ite, Finset.filter_ne', Finset.card_erase_of_mem] using this
    push_cast [Nat.cast_sub (by omega : 1 ≤ n)]
    field_simp

private theorem row_pair_bound (hn : 0 < n) (t : ℕ) (x y : Fin n → Bool) :
    tvDist ((transition n ^ t) x) ((transition n ^ t) y) ≤
      (1 - 1 / (n : ℝ)) ^ t * hammingDist x y := by
  induction t generalizing x y with
  | zero =>
    by_cases e : x = y
    · subst y
      simp [MathlibExt.Probability.MarkovMixing.tvDist_self]
    have dh : 1 ≤ hammingDist x y := (hammingDist_pos.mpr e)
    have hpoint (z : Fin n → Bool) :
        |(if x = z then (1 : ℝ) else 0) - (if y = z then 1 else 0)| ≤
          (if x = z then 1 else 0) + (if y = z then 1 else 0) := by
      split <;> split <;> norm_num
    simp only [pow_zero, one_mul, tvDist, Matrix.one_apply]
    calc
      _ ≤ (1 / 2 : ℝ) * ∑ z, ((if x = z then 1 else 0) + (if y = z then 1 else 0)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ ↦ hpoint z) (by norm_num)
      _ = 1 := by simp [Finset.sum_add_distrib]; norm_num
      _ ≤ _ := by exact_mod_cast dh
  | succ t ih =>
    change tvDist (fun z ↦ (transition n ^ (t + 1)) x z)
      (fun z ↦ (transition n ^ (t + 1)) y z) ≤ _
    simp only [pow_succ_row]
    refine (tv_average _ _).trans ?_
    calc
      _ ≤ 𝔼 a : Fin n × Bool, (1 - 1 / (n : ℝ)) ^ t *
          hammingDist (Function.update x a.1 a.2) (Function.update y a.1 a.2) :=
        Finset.expect_le_expect fun a _ ↦ ih _ _
      _ = _ := by rw [← Finset.mul_expect, avg_updated hn, pow_succ, mul_assoc]

private theorem avg_row (hn : 0 < n) (t : ℕ) (y : Fin n → Bool) :
    (𝔼 x, (transition n ^ t) x y) = 1 / (2 : ℝ) ^ n := by
  have hs := transition_stochastic hn
  have hc : transition n ∈ colStochastic ℝ (Fin n → Bool) := by
    refine mem_colStochastic_iff_sum.mpr ⟨fun i j ↦ nonneg_of_mem_rowStochastic hs, fun i ↦ ?_⟩
    simpa only [transition_symm _ i] using sum_row_of_mem_rowStochastic hs i
  rw [Fintype.expect_eq_sum_div_card,
    sum_col_of_mem_colStochastic ((colStochastic ℝ _).pow_mem hc t)]
  simp

/-- For $0 < n$, at time `t` the total variation distance of row `x` of $P^t$ from the uniform law
$1/2^n$ is at most $n (1 - 1/n)^t$. The uniform reference law is stationary by symmetry and
stochasticity. -/
theorem tvRow_le_geometric (hn : 0 < n) (t : ℕ) (x : Fin n → Bool) :
    tvRow (transition n ^ t) (fun _ ↦ 1 / (2 : ℝ) ^ n) x ≤ n * (1 - 1 / (n : ℝ)) ^ t := by
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hb : 0 ≤ 1 - 1 / (n : ℝ) := sub_nonneg.mpr ((div_le_one (by positivity)).mpr h1)
  have hh (y : Fin n → Bool) : (hammingDist x y : ℝ) ≤ n := by
    exact_mod_cast (show hammingDist x y ≤ n by
      simpa using hammingDist_le_card_fintype (x := x) (y := y))
  have havg := tv_average (fun _ : Fin n → Bool ↦ (transition n ^ t) x) (transition n ^ t)
  simp only [Fintype.expect_const, avg_row hn] at havg
  refine havg.trans (Finset.expect_le Finset.univ_nonempty fun y _ ↦ ?_)
  calc
    _ ≤ _ := row_pair_bound hn t x y
    _ ≤ (1 - 1 / (n : ℝ)) ^ t * n := mul_le_mul_of_nonneg_left (hh y) (pow_nonneg hb t)
    _ = _ := mul_comm _ _

/-- For $0 < n$, the geometric distance bound is no larger than $n \exp(-t/n)$. -/
theorem geometric_le_exp (hn : 0 < n) (t : ℕ) :
    (n : ℝ) * (1 - 1 / (n : ℝ)) ^ t ≤ n * Real.exp (-(t : ℝ) / n) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hb : 0 ≤ 1 - 1 / (n : ℝ) := sub_nonneg.mpr ((div_le_one (by positivity)).mpr hn1)
  have he : 1 - 1 / (n : ℝ) ≤ Real.exp (-(1 / (n : ℝ))) := by
    linarith [Real.add_one_le_exp (-(1 / (n : ℝ)))]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
  calc
    _ ≤ Real.exp (-(1 / (n : ℝ))) ^ t := pow_le_pow_left₀ hb he t
    _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring

private theorem mixed_ceiling (hn : 0 < n) {ε : ℝ} (hε : 0 < ε) :
    ∀ x, tvRow (transition n ^ ⌈n * Real.log (n / ε)⌉₊) (fun _ ↦ 1 / (2 : ℝ) ^ n) x ≤ ε := by
  intro x
  let t := ⌈n * Real.log (n / ε)⌉₊
  have hn' : (0 : ℝ) < n := by positivity
  have ht : (n : ℝ) * Real.log (n / ε) ≤ t := Nat.le_ceil _
  have hd : -(t : ℝ) / n ≤ Real.log ε - Real.log n := by
    rw [Real.log_div hn'.ne' hε.ne'] at ht
    apply (div_le_iff₀ hn').mpr
    linarith
  refine (tvRow_le_geometric hn t x).trans ((geometric_le_exp hn t).trans ?_)
  calc
    _ ≤ n * Real.exp (Real.log ε - Real.log n) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hd) hn'.le
    _ = ε := by rw [Real.exp_sub, Real.exp_log hε, Real.exp_log hn']; field_simp

/-- For positive dimension and tolerance, the least integer time at which **every** starting
vertex is within `ε` of uniform is at most `⌈n log n + n log(1/ε)⌉₊`. This is a natural
ceiling: it is zero if the real-valued expression is negative. -/
theorem mixingTime_le (hn : 0 < n) {ε : ℝ} (hε : 0 < ε) :
    ∃ t ≤ ⌈n * Real.log n + n * Real.log (1 / ε)⌉₊,
      IsLeast {s : ℕ | ∀ x, tvRow (transition n ^ s) (fun _ ↦ 1 / (2 : ℝ) ^ n) x ≤ ε} t := by
  classical
  have hw := mixed_ceiling hn hε
  have h : ∃ s : ℕ, ∀ x, tvRow (transition n ^ s) (fun _ ↦ 1 / (2 : ℝ) ^ n) x ≤ ε := ⟨_, hw⟩
  have hlog : (n : ℝ) * Real.log n + n * Real.log (1 / ε) = n * Real.log (n / ε) := by
    rw [one_div, Real.log_inv, Real.log_div (by positivity) hε.ne']
    ring
  rw [hlog]
  exact ⟨Nat.find h, Nat.find_min' h hw, Nat.find_spec h, fun _ hs ↦ Nat.find_min' h hs⟩

end MathlibExt.Probability.HypercubeRefresh
