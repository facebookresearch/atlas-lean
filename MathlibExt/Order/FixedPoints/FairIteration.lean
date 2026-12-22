/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Order.FixedPoints
public import Mathlib.Data.Fintype.Card

/-!
# Fixed points under scheduled inflationary iteration

Each step selects one monotone inflationary map. A round is any finite block
in which every map occurs; neither its length nor its ordering need be fixed.
If a round makes no progress, its value is fixed by every map. With finitely
many possible values, a round with no progress occurs before the carrier
cardinality, and the shared fixed point is the least one above the seed.
-/

public section

namespace Order

variable {α ι : Type*}

/-- Apply the scheduled map at each step, starting from the supplied seed. -/
@[expose] def scheduledIterate (f : ι → α → α) (schedule : ℕ → ι) (seed : α) : ℕ → α
  | 0 => seed
  | n + 1 => f (schedule n) (scheduledIterate f schedule seed n)

/-- Inflationary updates make the run nondecreasing. -/
theorem scheduledIterate_monotone [Preorder α] (f : ι → α → α) (schedule : ℕ → ι)
    (seed : α) (inflate : ∀ i x, x ≤ f i x) : Monotone (scheduledIterate f schedule seed) :=
  monotone_nat_of_le_succ fun n ↦ inflate (schedule n) (scheduledIterate f schedule seed n)

/-- If the seed is below a common pre-fixed point, every scheduled iterate is below it. -/
theorem scheduledIterate_le_of_prefixed [Preorder α] (f : ι → α → α) (schedule : ℕ → ι)
    {seed upper : α} (mono : ∀ i, Monotone (f i)) (initial : seed ≤ upper)
    (prefixed : ∀ i, f i upper ≤ upper) (n : ℕ) : scheduledIterate f schedule seed n ≤ upper := by
  induction n with
  | zero => exact initial
  | succ n ih => exact (mono (schedule n) ih).trans (prefixed (schedule n))

/-- If the endpoints of a covering round are equal, every map fixes that value. -/
theorem scheduledIterate_fixed_of_covering_plateau [PartialOrder α]
    (f : ι → α → α) (schedule : ℕ → ι) (seed : α) (inflate : ∀ i x, x ≤ f i x)
    (start stop : ℕ) (covers : ∀ i, ∃ k, start ≤ k ∧ k < stop ∧ schedule k = i)
    (plateau : scheduledIterate f schedule seed stop = scheduledIterate f schedule seed start)
    (i : ι) :
    f i (scheduledIterate f schedule seed start) = scheduledIterate f schedule seed start := by
  let run := scheduledIterate f schedule seed
  have increasing : Monotone run := scheduledIterate_monotone f schedule seed inflate
  obtain ⟨k, hk₁, hk₂, hki⟩ := covers i
  have same (n : ℕ) (hl : start ≤ n) (hr : n ≤ stop) : run n = run start :=
    le_antisymm ((increasing hr).trans plateau.le) (increasing hl)
  have step : run (k + 1) = f (schedule k) (run k) := rfl
  rw [same (k + 1) (by omega) (by omega), same k hk₁ (by omega), hki] at step
  exact step.symm

/-- In a finite order, some covering round strictly before the carrier count
starts at the least common fixed point above the seed. The start index here
counts rounds, not individual updates. All later scheduled values agree. -/
theorem scheduledIterate_stabilizes_of_coveringRounds [PartialOrder α] [Fintype α]
    (f : ι → α → α) (schedule : ℕ → ι) (seed : α) (mono : ∀ i, Monotone (f i))
    (inflate : ∀ i x, x ≤ f i x) (boundary : ℕ → ℕ) (boundMono : Monotone boundary)
    (covers : ∀ r i, ∃ k, boundary r ≤ k ∧ k < boundary (r + 1) ∧ schedule k = i) :
    ∃ r < Fintype.card α, ∃ value : α,
      (∀ n ≥ boundary r, scheduledIterate f schedule seed n = value) ∧
      IsLeast {x | seed ≤ x ∧ ∀ i, f i x = x} value := by
  let run := scheduledIterate f schedule seed
  let rounds (r : ℕ) := run (boundary r)
  have increasing : Monotone run := scheduledIterate_monotone f schedule seed inflate
  have roundMono : Monotone rounds := increasing.comp boundMono
  have somePlateau : ∃ r < Fintype.card α, rounds (r + 1) = rounds r := by
    by_contra none
    let pref (i : Fin (Fintype.card α + 1)) := rounds i.val
    have distinct (i j : Fin (Fintype.card α + 1)) (h : i.val < j.val)
        (eq : pref i = pref j) : False := by
      have hi := Nat.lt_of_lt_of_le h (Nat.le_of_lt_succ j.isLt)
      have upper := roundMono (show i.val + 1 ≤ j.val from h)
      have lower := roundMono (Nat.le_succ i.val)
      exact none ⟨i.val, hi, le_antisymm (upper.trans eq.ge) lower⟩
    have inj : Function.Injective pref := by
      intro i j eq
      apply Fin.ext
      rcases Nat.lt_trichotomy i.val j.val with h | h | h
      · exact (distinct i j h eq).elim
      · exact h
      · exact (distinct j i h eq.symm).elim
    have impossible := Fintype.card_le_of_injective pref inj
    rw [Fintype.card_fin] at impossible
    omega
  obtain ⟨r, hr, plateau⟩ := somePlateau
  have fixes := scheduledIterate_fixed_of_covering_plateau f schedule seed inflate
    (boundary r) (boundary (r + 1)) (covers r) plateau
  refine ⟨r, hr, rounds r, ?_, ⟨⟨increasing (Nat.zero_le _), fixes⟩, ?_⟩⟩
  · have stays (k : ℕ) : run (boundary r + k) = rounds r := by
      induction k with
      | zero => rfl
      | succ k ih =>
        change f (schedule (boundary r + k)) (run (boundary r + k)) = rounds r
        rw [ih]
        exact fixes _
    intro n hn
    have eq : boundary r + (n - boundary r) = n := by omega
    exact (congrArg run eq).symm.trans (stays (n - boundary r))
  · intro x hx
    exact scheduledIterate_le_of_prefixed f schedule mono hx.1 (fun i ↦ (hx.2 i).le) _

end Order
