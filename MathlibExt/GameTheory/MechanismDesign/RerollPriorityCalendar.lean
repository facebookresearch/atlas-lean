/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # One carryable priority retry on an ordered calendar -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.RerollPriorityCalendar

/-- **Extra value of a retry right carried from one priority draw to the next.**
At an entry $(p,g)$ an unfavorable outcome occurs independently with probability
$p$. Spending the sole retry then gives expected incremental benefit $g$; saving
it keeps later opportunities. An unused right is worth $z$ at the horizon. In
ordinary play only the current outcome is known. In the advance-information
benchmark every eligible date is known when deciding where to spend the right.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.5, p. 83, specifies independent
random choices. The exercise right and the two information conventions are defined here. -/
def extra (advance : Bool) : List (ℝ × ℝ) → ℝ → ℝ
  | [], z => z
  | (p, g)::L, z => (1 - p) * extra advance L z + p * (if advance then extra advance L (max g z)
      else max g (extra advance L z))

/-- **Highest retry gain first can remove the entire cost of not knowing future eligibility.**
For any finite calendar with independent opportunities, probabilities in the unit
interval, nonnegative gains and any terminal value, advance knowledge gives an
order-independent upper bound on the ordinary value. Scheduling entries by
nonincreasing conditional gain attains that bound, regardless of the individual
eligibility probabilities. Two unequal entries can strictly distinguish orders;
nevertheless the same adjacent transposition can cease to matter in front of a
sufficiently valuable later opportunity. All comparisons concern the value in
excess of the schedule without a retry right.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.5, p. 83, supplies the independent
choice convention. The scheduling result is derived here. -/
theorem order (L M : List (ℝ × ℝ)) (same : L.Perm M)
    (valid : ∀ e ∈ L, 0 ≤ e.1 ∧ e.1 ≤ 1 ∧ 0 ≤ e.2)
    (sorted : M.Pairwise fun a b => b.2 ≤ a.2) (z : ℝ) :
    extra false L z≤extra true L z ∧ extra false M z=extra true L z ∧
      extra true L z=extra true M z ∧
        let a : ℝ × ℝ := (1 / 2, 4); let b : ℝ × ℝ := (1 / 2, 1); let c : ℝ × ℝ := (1 / 2, 10)
        extra false [b, a] 0<extra false [a, b] 0 ∧
          extra false [b, a, c] 0=extra false [a, b, c] 0 := by
  let legal := fun (T : List (ℝ × ℝ)) => ∀ e ∈ T, 0≤e.1 ∧ e.1≤1 ∧ 0≤e.2
  have oracle : ∀ T, legal T → (∀ x, x≤extra true T x) ∧ Monotone (extra true T) := by
    intro T; induction T with
    | nil => intro _; exact ⟨fun _ => le_rfl, fun _ _ h => h⟩
    | cons e T ih =>
      rintro h; obtain ⟨p, g⟩ := e; obtain ⟨pn, pu, _⟩ := h (p, g) (by simp)
      obtain ⟨low, mono⟩ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
      constructor
      · intro v; simp only [extra,↓reduceIte]
        nlinarith only [mul_nonneg (sub_nonneg.mpr pu) (sub_nonneg.mpr (low v)),
          mul_nonneg pn (sub_nonneg.mpr ((le_max_right g v).trans (low _)))]
      · intro x y xy; simp only [extra,↓reduceIte]; exact add_le_add
          (mul_le_mul_of_nonneg_left (mono xy) (sub_nonneg.mpr pu))
          (mul_le_mul_of_nonneg_left (mono (max_le_max_left _ xy)) pn)
  have compare T (h : legal T) v : extra false T v≤extra true T v := by
    induction T with
    | nil => rfl
    | cons e T ih =>
      obtain ⟨p, g⟩ := e; obtain ⟨pn, pu, _⟩ := h (p, g) (by simp)
      have ht : legal T := fun x hx => h x (List.mem_cons_of_mem _ hx)
      obtain ⟨low, mono⟩ := oracle T ht; simp only [extra, Bool.false_eq_true,↓reduceIte]
      apply add_le_add (mul_le_mul_of_nonneg_left (ih ht) (sub_nonneg.mpr pu))
      apply mul_le_mul_of_nonneg_left _ pn; exact max_le ((le_max_left ..).trans (low _))
        ((ih ht).trans (mono (le_max_right ..)))
  have capped T v (h : ∀ e : ℝ × ℝ, e ∈ T → e.2≤v) : extra true T v=v := by
    induction T with
    | nil => rfl
    | cons e T ih =>
      obtain ⟨p, g⟩ := e; have cap : g≤v := h (p, g) (by simp)
      simp only [extra,↓reduceIte, max_eq_right cap,
        ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]; ring
  have eq T (h : legal T) (desc : T.Pairwise fun a b => b.2≤a.2) v :
      extra false T v=extra true T v := by
    induction T with
    | nil => rfl
    | cons e T ih =>
      obtain ⟨p, g⟩ := e; obtain ⟨smaller, sortedT⟩ := List.pairwise_cons.mp desc
      have ht : legal T := fun x hx => h x (List.mem_cons_of_mem _ hx)
      obtain ⟨low, mono⟩ := oracle T ht
      have cv := capped T (max g v) (fun e he => (smaller e he).trans (le_max_left ..))
      simp only [extra, Bool.false_eq_true,↓reduceIte, ih ht sortedT, cv]
      have up := mono (le_max_right g v); rw [cv] at up
      rw [show max g (extra true T v)=max g v from le_antisymm (max_le (le_max_left ..) up)
        (max_le_max_left _ (low v))]
  have perm {A B : List (ℝ × ℝ)} (p : A.Perm B) : ∀ v, extra true A v=extra true B v := by
    induction p with
    | nil => intro _; rfl
    | cons e _ ih => obtain ⟨f, g⟩ := e; intro v; simp only [extra,↓reduceIte, ih]
    | swap x y T =>
      obtain ⟨p, a⟩ := x; obtain ⟨q, b⟩ := y; intro v; simp only [extra,↓reduceIte]
      rw [max_left_comm a b v]; ring
    | trans _ _ ih jh => intro v; exact (ih v).trans (jh v)
  have hM : legal M := fun e he => valid e (same.mem_iff.mpr he)
  refine ⟨compare L valid z, (eq M hM sorted z).trans (perm same z).symm, perm same z, ?_⟩
  norm_num [extra]

end MathlibExt.GameTheory.RerollPriorityCalendar
