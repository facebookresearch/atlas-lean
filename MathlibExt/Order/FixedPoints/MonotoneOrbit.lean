/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Order.FixedPoints
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Find

/-!
# Cycles of monotone maps on finite partial orders

On a periodic orbit of a monotone self-map, comparable values coincide.
On a finite carrier, the first repeated iterate bounds the sum of the
transient length and the positive period. The loop has no comparable
distinct positions. Thus on finite linear orders every orbit stabilizes,
whereas on partial orders an orbit can circulate through an antichain.
-/

public section

open Function

namespace Order

variable {α : Type*}

private theorem iterate_return_at_shift (f : α → α) (x : α) {p : ℕ} (h : f^[p] x = x)
    (n : ℕ) : f^[p] (f^[n] x) = f^[n] x := by
  rw [← iterate_add_apply, Nat.add_comm p n, iterate_add_apply, h]

private theorem periodic_step_eq_of_comparable [PartialOrder α] {f : α → α} (hf : Monotone f)
    {x : α} {p : ℕ} (positive : 0 < p) (returns : f^[p] x = x) (k : ℕ)
    (comparable : x ≤ f^[k] x ∨ f^[k] x ≤ x) : f^[k] x = x := by
  let g := f^[k]
  have multiple (m : ℕ) : f^[p]^[m] x = x := by
    induction m with
    | zero => rfl
    | succ m ih => rw [iterate_succ_apply', ih, returns]
  have returned : g^[p] x = x := by
    change f^[k]^[p] x = x
    rw [← iterate_mul, Nat.mul_comm k p, iterate_mul]
    exact multiple k
  rcases comparable with h | h
  · have increase (n : ℕ) : g^[n] x ≤ g^[n + 1] x := by
      rw [iterate_succ_apply g n x]
      exact ((hf.iterate k).iterate n) h
    have leReturn := monotone_nat_of_le_succ increase (show 1 ≤ p from positive)
    rw [returned, iterate_one] at leReturn
    exact le_antisymm leReturn h
  · have decrease (n : ℕ) : g^[n + 1] x ≤ g^[n] x := by
      rw [iterate_succ_apply g n x]
      exact ((hf.iterate k).iterate n) h
    have lower (t : ℕ) : g^[t + 1] x ≤ g x := by
      induction t with
      | zero => rw [iterate_one]
      | succ t ih => exact (decrease (t + 1)).trans ih
    have leReturn := lower (p - 1)
    rw [show p - 1 + 1 = p by omega, returned] at leReturn
    exact le_antisymm h leReturn

/-- If a monotone orbit returns to its starting point at a positive time,
any two comparable values along the orbit are equal. -/
theorem periodic_iterates_eq_of_le [PartialOrder α] {f : α → α} (hf : Monotone f)
    {x : α} {p : ℕ} (positive : 0 < p) (returns : f^[p] x = x) (i j : ℕ)
    (h : f^[i] x ≤ f^[j] x) : f^[i] x = f^[j] x := by
  have extend (a b : ℕ) (hab : a ≤ b) : f^[b - a] (f^[a] x) = f^[b] x := by
    rw [← iterate_add_apply, show b - a + a = b by omega]
  by_cases order : i ≤ j
  · have h' : f^[i] x ≤ f^[j - i] (f^[i] x) := (extend i j order).symm ▸ h
    have same := periodic_step_eq_of_comparable hf positive (iterate_return_at_shift f x returns i)
      (j - i) (Or.inl h')
    exact same.symm.trans (extend i j order)
  · have order' : j ≤ i := by omega
    have h' : f^[i - j] (f^[j] x) ≤ f^[j] x := (extend j i order').symm ▸ h
    have same := periodic_step_eq_of_comparable hf positive (iterate_return_at_shift f x returns j)
      (i - j) (Or.inr h')
    exact (extend j i order').symm.trans same

/-- A finite monotone orbit has a periodic tail with antichain loop.
The transient length plus the positive period is at most the carrier cardinality.
Comparable values at two positions within one traversal have the same index. -/
theorem monotone_orbit_antichain_of_fintype [PartialOrder α] [Fintype α]
    {f : α → α} (hf : Monotone f) (x : α) :
    ∃ (start period : ℕ), 0 < period ∧ start + period ≤ Fintype.card α ∧
      (∀ n ≥ start, f^[n + period] x = f^[n] x) ∧
      ∀ i j : Fin period, f^[start + i.val] x ≤ f^[start + j.val] x → i = j := by
  classical
  let run (n : ℕ) := f^[n] x
  let repeats (j : ℕ) := ∃ i < j, run i = run j
  have finiteRepeat : ∃ j ≤ Fintype.card α, repeats j := by
    by_contra none
    let prefixRun (i : Fin (Fintype.card α + 1)) := run i.val
    have distinct (i j : Fin (Fintype.card α + 1)) (h : i.val < j.val)
        (e : prefixRun i = prefixRun j) : False :=
      none ⟨j.val, Nat.le_of_lt_succ j.isLt, i.val, h, e⟩
    have injective : Injective prefixRun := by
      intro i j e
      apply Fin.ext
      rcases Nat.lt_trichotomy i.val j.val with h | h | h
      · exact (distinct i j h e).elim
      · exact h
      · exact (distinct j i h e.symm).elim
    have count := Fintype.card_le_of_injective prefixRun injective
    rw [Fintype.card_fin] at count
    omega
  obtain ⟨j, hj, hrepeats⟩ := finiteRepeat
  have someRepeat : ∃ n, repeats n := ⟨j, hrepeats⟩
  let stop := Nat.find someRepeat
  have bound : stop ≤ Fintype.card α := (Nat.find_min' someRepeat hrepeats).trans hj
  obtain ⟨start, hstart, same⟩ : repeats stop := Nat.find_spec someRepeat
  let period := stop - start
  have hp : 0 < period := by omega
  have hstop : start + period = stop := by omega
  have offset (n : ℕ) : f^[n] (run start) = run (start + n) := by
    change f^[n] (f^[start] x) = f^[start + n] x
    rw [← iterate_add_apply, Nat.add_comm n start]
  have returns : f^[period] (run start) = run start := by
    rw [offset, hstop, same]
  have prefixDistinct (i j : Fin period) (h : i.val < j.val)
      (e : run (start + i.val) = run (start + j.val)) : False := by
    have hj := j.isLt
    have beforeStop : start + j.val < stop := by omega
    have earlier : repeats (start + j.val) := ⟨start + i.val, by omega, e⟩
    exact (Nat.not_lt_of_ge (Nat.find_min' someRepeat earlier)) beforeStop
  refine ⟨start, period, hp, hstop ▸ bound, ?_, ?_⟩
  · intro n hn
    have index : start + (n - start) = n := by omega
    have ret : f^[period] (run n) = run n := by
      rw [← index, ← offset]
      exact iterate_return_at_shift f (run start) returns (n - start)
    change f^[n + period] x = run n
    rw [Nat.add_comm n period, iterate_add_apply]
    exact ret
  · intro i j h
    have le : f^[i.val] (run start) ≤ f^[j.val] (run start) := by
      rw [offset, offset]
      exact h
    have e := periodic_iterates_eq_of_le hf hp returns i.val j.val le
    rw [offset, offset] at e
    apply Fin.ext
    rcases Nat.lt_trichotomy i.val j.val with h | h | h
    · exact (prefixDistinct i j h e).elim
    · exact h
    · exact (prefixDistinct j i h e.symm).elim

/-- Every orbit of a monotone endomap of a finite linear order is eventually
constant, even when the starting element is not bottom. -/
theorem monotone_linear_orbit_stabilizes_of_fintype [LinearOrder α] [Fintype α]
    {f : α → α} (hf : Monotone f) (x : α) :
    ∃ start < Fintype.card α, ∀ n ≥ start, f^[n + 1] x = f^[n] x := by
  obtain ⟨start, p, hp, bound, tail, anti⟩ := monotone_orbit_antichain_of_fintype hf x
  have one : p = 1 := by
    by_contra ne
    let i : Fin p := ⟨0, hp⟩
    let j : Fin p := ⟨1, by omega⟩
    have distinct : i ≠ j := fun e ↦ Nat.zero_ne_one (congrArg Fin.val e)
    rcases le_total (f^[start + i.val] x) (f^[start + j.val] x) with h | h
    · exact distinct (anti i j h)
    · exact distinct (anti j i h).symm
  exact ⟨start, by omega, fun n hn ↦ one ▸ tail n hn⟩

end Order
