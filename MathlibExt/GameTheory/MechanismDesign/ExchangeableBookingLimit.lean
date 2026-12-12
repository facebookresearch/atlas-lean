/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic

/-! # Booking limits with dependent, exchangeable attendance -/

@[expose] public section
namespace MathlibExt.GameTheory.ExchangeableBookingLimit
open Finset

/-- **Number arriving from the first bookings.** In a realized attendance sequence the
first $k$ bookings have been accepted and later requests are not admitted. Count one
arrival for each accepted booking that shows. A provider with capacity $C$ compensates
exactly $\max(0,N_k-C)$ customers. No independence or identical marginal assumption is
needed to compute the realized count.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 2.13, p. 52, concerns inventory under
uncertain demand. The count for bookings with possible no-shows is defined here. -/
def arrivals (x : ℕ → Bool) (k : ℕ) := ∑ i ∈ range k, if x i then 1 else 0

/-- **All optimal booking limits under exchangeable attendance.** Fix $n$ potential
reservations. Suppose swapping the attendance of any adjacent two among them preserves
the weighted scenario law. The marginal expected number bumped by booking $k+1$ is the
mass of scenarios where it shows and the first $k$ already fill capacity. These marginal
masses are nondecreasing: correlation alone does not invalidate the booking-limit rule.
For fee $f$ per accepted booking and compensation $b≥0$ per bumped arrival, a limit is
optimal exactly when the last accepted marginal compensation is at most $f$ and the
first rejected one is at least $f$, omitting missing endpoint conditions. Equalities
may give several best limits. Scenario weights are nonnegative and may sum to one for
the probability interpretation; the fee is counted once per accepted reservation.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 2.13, p. 52, treats uncertain demand.
The dependent-attendance marginal cost and optimal limit test are proved here. -/
theorem limits {S : Type*} [Fintype S] (p : S → ℝ) (x : S → ℕ → Bool) (C n : ℕ) (f b : ℝ)
    (nn : ∀ s, 0 ≤ p s) (comp : 0 ≤ b)
    (law : ∀ k, k + 1 < n → ∃ e : S ≃ S, ∀ s, p (e s) = p s ∧ ∀ i,
      x (e s) i = x s (Equiv.swap k (k + 1) i)) :
    let m := fun k => ∑ s, if x s k=true ∧ C ≤ arrivals (x s) k then p s else 0
    let P := fun k : ℕ => f * k - b * (∑ s, p s * ((arrivals (x s) k - C : ℕ) : ℝ))
    (∀ k, P (k + 1) - P k=f - b * m k) ∧ (∀ k, k + 1 < n → m k ≤ m (k + 1)) ∧
      ∀ k ≤ n, (∀ j ≤ n, P j ≤ P k) ↔ (0 < k → b * m (k - 1) ≤ f) ∧ (k < n → f ≤ b * m k) := by
  classical
  intro m P
  have size s k : arrivals (x s) (k + 1)=arrivals (x s) k + (if x s k then 1 else 0) :=
    sum_range_succ ..
  have step k : P (k + 1) - P k=f - b * m k := by
    have delta s :
        p s * ((arrivals (x s) (k + 1) - C : ℕ) : ℝ) - p s * ((arrivals (x s) k - C : ℕ) : ℝ)=
        (if x s k=true ∧ C ≤ arrivals (x s) k then p s else 0) := by
      rw [size]; cases h : x s k <;> simp only [Bool.false_eq_true, ite_false, ite_true, false_and,
        true_and, add_zero, sub_self]
      split_ifs with full
      · have e : arrivals (x s) k + 1 - C=(arrivals (x s) k - C) + 1 := by omega
        rw [e, Nat.cast_add, Nat.cast_one]; ring
      · simp [Nat.sub_eq_zero_of_le (by omega : arrivals (x s) k + 1 ≤ C),
          Nat.sub_eq_zero_of_le (by omega : arrivals (x s) k ≤ C)]
    have eq := sum_congr (s₁ := (univ : Finset S)) rfl (fun s _ => delta s)
    rw [sum_sub_distrib] at eq; dsimp [P, m]; push_cast; linear_combination -b * eq
  have inc k (kn : k + 1 < n) : m k ≤ m (k + 1) := by
    obtain ⟨e, swap⟩ := law k kn
    let h := fun s : S => if x s k=true ∧ C ≤ arrivals (x s) k then p s else 0
    change (∑ s, h s) ≤ _; rw [← Equiv.sum_comp e h]; apply sum_le_sum; intro s _
    have same : arrivals (x (e s)) k=arrivals (x s) k := by
      apply sum_congr rfl; intro i hi; have lt := mem_range.mp hi
      rw [(swap s).2, Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
    dsimp [h]; rw [same, (swap s).1, (swap s).2, Equiv.swap_apply_left, size]; split_ifs <;> grind
  have mono i j (ij : i ≤ j) (jn : j < n) : m i ≤ m j := by
    induction j, ij using Nat.le_induction with
    | base => exact le_rfl
    | succ j ij ih => exact (ih (by omega)).trans (inc j jn)
  refine ⟨step, inc, ?_⟩; intro k kn; constructor
  · intro best; constructor
    · intro pos; have z := step (k - 1); rw [Nat.sub_add_cancel pos] at z
      linarith [best (k - 1) (by omega)]
    · intro room; linarith [step k, best (k + 1) room]
  · rintro ⟨left, right⟩ j jn; rcases le_total j k with jk|kj
    · have rise i (hi : i < k) : P i ≤ P (i + 1) := by
        have v := mul_le_mul_of_nonneg_left (mono i (k - 1) (by omega) (by omega)) comp
        linarith [step i, left (by omega)]
      have walk : ∀ l, j ≤ l → l ≤ k → P j ≤ P l := by
        intro l jl; induction l, jl using Nat.le_induction with
        | base => intro _; exact le_rfl
        | succ i ji ih => intro l; exact (ih (by omega)).trans (rise i (by omega))
      exact walk k jk le_rfl
    · induction j, kj using Nat.le_induction with
      | base => exact le_rfl
      | succ i ki ih =>
        have z := mul_le_mul_of_nonneg_left (mono k i ki (by omega)) comp
        linarith [step i, right (by omega), ih (by omega)]

end MathlibExt.GameTheory.ExchangeableBookingLimit
