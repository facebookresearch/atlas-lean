/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.NumberTheory.AKS.Ref
public import Mathlib.Logic.Function.Iterate

/-!
# The recursions of the arithmetic AKS test as iterations

Each bounded recursion in `Cslib.Algorithms.Lean.AKS.Ref` is the iteration of a step function on
a tuple of natural numbers and booleans, for a number of rounds equal to its fuel. A counting
loop of a binary register program runs such a step once per round, so these identities connect
the loops of the AKS program to the reference functions. The file also collects the value bounds
the step counts of those loops depend on.
-/

@[expose] public section

namespace Cslib.Complexity.BinReg.AKSModel

open Cslib.Algorithms.Lean.AKS.Ref Function

/-! ### Searches over a range -/

/-- **One round of an `any` loop.** Test the current value and move to the next one. -/
def anyStep (f : ℕ → Bool) (p : ℕ × Bool) : ℕ × Bool := (p.1 + 1, p.2 || f p.1)

/-- **`any` over a range as an iteration.** -/
theorem anyStep_iterate (f : ℕ → Bool) (k s : ℕ) (acc : Bool) :
    (anyStep f)^[k] (s, acc) = (s + k, acc || (List.range' s k).any f) := by
  induction k generalizing s acc with
  | zero => simp
  | succ k ih =>
    rw [iterate_succ_apply, anyStep, ih, List.range'_succ]
    simp only [List.any_cons, Bool.or_assoc]
    exact Prod.ext (by simp; omega) rfl

/-- **One round of an `all` loop.** Test the current value and move to the next one. -/
def allStep (f : ℕ → Bool) (p : ℕ × Bool) : ℕ × Bool := (p.1 + 1, p.2 && f p.1)

/-- **`all` over a range as an iteration.** -/
theorem allStep_iterate (f : ℕ → Bool) (k s : ℕ) (acc : Bool) :
    (allStep f)^[k] (s, acc) = (s + k, acc && (List.range' s k).all f) := by
  induction k generalizing s acc with
  | zero => simp
  | succ k ih =>
    rw [iterate_succ_apply, allStep, ih, List.range'_succ]
    simp only [List.all_cons, Bool.and_assoc]
    exact Prod.ext (by simp; omega) rfl

/-! ### Integer roots -/

/-- **One round of the root search.** -/
def rootStep (n b : ℕ) (p : ℕ × ℕ) : ℕ × ℕ :=
  if p.1 + 1 < p.2 then
    if ((p.1 + p.2) / 2) ^ b ≤ n then ((p.1 + p.2) / 2, p.2) else (p.1, (p.1 + p.2) / 2)
  else p

/-- **The root search as an iteration.** -/
theorem rootSearch_eq_iterate (n b fuel lo hi : ℕ) :
    rootSearch n b fuel lo hi = ((rootStep n b)^[fuel] (lo, hi)).1 := by
  induction fuel generalizing lo hi with
  | zero => rfl
  | succ k ih =>
    rw [iterate_succ_apply]
    by_cases h : lo + 1 < hi
    · by_cases h2 : ((lo + hi) / 2) ^ b ≤ n
      · simp only [rootSearch, h, h2, ↓reduceIte, rootStep]
        exact ih _ _
      · simp only [rootSearch, h, h2, ↓reduceIte, ↓reduceIte, rootStep]
        exact ih _ _
    · have hfix : rootStep n b (lo, hi) = (lo, hi) := by simp only [rootStep, h, ↓reduceIte]
      simp only [rootSearch, h, ↓reduceIte, hfix, iterate_fixed hfix]

/-- **The root search keeps its interval.** -/
theorem rootStep_bounds {n b : ℕ} {p : ℕ × ℕ} (h1 : p.1 < p.2) (h2 : p.2 ≤ n + 1) :
    (rootStep n b p).1 < (rootStep n b p).2 ∧ (rootStep n b p).2 ≤ n + 1 := by
  unfold rootStep
  split_ifs <;> (try simp) <;> omega

/-- **Iterated root search keeps its interval.** -/
theorem rootStep_iterate_bounds {n b : ℕ} (k : ℕ) {p : ℕ × ℕ} (h1 : p.1 < p.2)
    (h2 : p.2 ≤ n + 1) :
    ((rootStep n b)^[k] p).1 < ((rootStep n b)^[k] p).2 ∧ ((rootStep n b)^[k] p).2 ≤ n + 1 := by
  induction k with
  | zero => exact ⟨h1, h2⟩
  | succ k ih =>
    rw [iterate_succ_apply']
    exact rootStep_bounds ih.1 ih.2

/-- **Integer roots are at most the radicand.** -/
theorem rootFloor_le (n b : ℕ) : rootFloor n b ≤ n := by
  have := (rootStep_iterate_bounds (n := n) (b := b) (Nat.size n + 1)
    (p := (0, n + 1)) (by simp) le_rfl)
  rw [rootFloor, rootSearch_eq_iterate]
  omega

/-! ### The modulus search -/

/-- **One round of the order loop.** The flag is still true while no power was `1`. -/
def orderStep (n r : ℕ) (p : Bool × ℕ) : Bool × ℕ :=
  if p.1 then (if p.2 * n % r = 1 then (false, p.2 * n % r) else (true, p.2 * n % r)) else p

/-- **The order loop as an iteration.** -/
theorem orderLoop_eq_iterate (n r k x : ℕ) :
    orderLoop n r k x = ((orderStep n r)^[k] (true, x)).1 := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [iterate_succ_apply]
    by_cases h : x * n % r = 1
    · have hfix : orderStep n r (false, 1) = (false, 1) := by simp [orderStep]
      simp [orderLoop, orderStep, h, iterate_fixed hfix]
    · simp only [orderLoop, h, ↓reduceIte, orderStep, ↓reduceIte]
      exact ih _

/-- **The order loop stays below the modulus.** -/
theorem orderStep_lt {n r : ℕ} (hr : 0 < r) {p : Bool × ℕ} (h : p.2 < r) :
    (orderStep n r p).2 < r := by
  unfold orderStep
  split_ifs <;> simp [Nat.mod_lt _ hr, h]

/-- **One round of the modulus search.** The flag becomes true once a good modulus is found. -/
def findStep (n : ℕ) (p : Bool × ℕ) : Bool × ℕ :=
  if p.1 then p else if goodRef n p.2 then (true, p.2) else (false, p.2 + 1)

/-- **The modulus search as an iteration.** -/
theorem findR_eq_iterate (n fuel r : ℕ) : findR n fuel r = ((findStep n)^[fuel] (false, r)).2 := by
  induction fuel generalizing r with
  | zero => rfl
  | succ k ih =>
    rw [iterate_succ_apply]
    by_cases h : goodRef n r
    · have hfix : findStep n (true, r) = (true, r) := by simp [findStep]
      simp [findR, findStep, h, iterate_fixed hfix]
    · simp only [findR, h, findStep, Bool.false_eq_true, ↓reduceIte]
      exact ih _

/-- **Bounds of the modulus search.** -/
theorem findR_bounds (n fuel r : ℕ) : r ≤ findR n fuel r ∧ findR n fuel r ≤ r + fuel := by
  induction fuel generalizing r with
  | zero => simp [findR]
  | succ k ih =>
    by_cases h : goodRef n r
    · simp [findR, h]
    · simp only [findR, h, Bool.false_eq_true, ↓reduceIte]
      have := ih (r + 1)
      omega

/-- **The modulus search keeps its candidate bounded.** -/
theorem findStep_iterate_le (n : ℕ) (k : ℕ) (p : Bool × ℕ) :
    ((findStep n)^[k] p).2 ≤ p.2 + k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iterate_succ_apply']
    have h1 : ∀ q : Bool × ℕ, (findStep n q).2 ≤ q.2 + 1 := fun q => by
      unfold findStep
      split_ifs <;> (try simp)
    have := h1 ((findStep n)^[k] p)
    omega

/-- **The AKS modulus is at least `2`.** -/
theorem two_le_aksRRef (n : ℕ) : 2 ≤ aksRRef n := (findR_bounds n _ 2).1

/-- **The AKS modulus is small.** -/
theorem aksRRef_le (n : ℕ) : aksRRef n ≤ Nat.size n ^ 5 + 4 := by
  have := (findR_bounds n (Nat.size n ^ 5 + 2) 2).2
  rw [aksRRef]
  omega

/-! ### Small factors -/

/-- **Small factors by divisibility.** The small-factor test asks for a common factor with some
`a ≤ min r (n - 1)`; equivalently some `a ≥ 2` in that range divides `n`. -/
theorem smallFactorRef_eq (n r : ℕ) :
    smallFactorRef n r = (List.range' 2 (min r (n - 1) - 1)).any fun a => n % a == 0 := by
  rw [smallFactorRef, Bool.eq_iff_iff]
  simp only [List.any_eq_true, List.mem_range'_1, decide_eq_true_eq, beq_iff_eq]
  constructor
  · rintro ⟨a, ⟨ha1, ha2⟩, hg⟩
    refine ⟨Nat.gcd a n, ⟨by omega, ?_⟩, Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_right a n)⟩
    have := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left a n)
    omega
  · rintro ⟨a, ⟨ha1, ha2⟩, hd⟩
    refine ⟨a, ⟨ha1, ha2⟩, ?_⟩
    rw [Nat.gcd_eq_left (Nat.dvd_of_mod_eq_zero hd)]
    omega

end Cslib.Complexity.BinReg.AKSModel
