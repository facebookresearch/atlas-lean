/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.InformationTheory.Hamming
import Mathlib.Data.List.MinMax

/-!
# Tensor decoding by shared column erasure thresholds

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§14.4, Exercise 14.1(1), p. 298, asks for efficient decoding of binary linear tensor codes below
half the product distance; the shared-threshold construction and correctness for general
alphabets are developed here, without a runtime bound. -/

public section

namespace Cslib.CodingTheory.TensorReliability

open Finset

variable {A : Type*} [DecidableEq A] {m n : ℕ}

private abbrev Grid (m n : ℕ) (A : Type*) := Fin m × Fin n → A
private abbrev col (x : Grid m n A) (j : Fin n) := fun i ↦ x (i, j)
private abbrev row (x : Grid m n A) (i : Fin m) := fun j ↦ x (i, j)
private abbrev valid (R : Set (Fin n → A)) (C : Set (Fin m → A)) (x : Grid m n A) :=
  (∀ i, row x i ∈ R) ∧ ∀ j, col x j ∈ C

private def penalty (a : A) (o : Option A) : ℕ := o.elim 1 (fun b ↦ if b = a then 0 else 2)

private def table (C : Set (Fin m → A)) [DecidablePred (· ∈ C)] (d : ℕ)
    (D : (Fin m → A) → (Fin m → A)) (y : Grid m n A) := Vector.ofFn fun j : Fin n ↦
  let v := D (col y j)
  (v, if v ∈ C then min d (2 * hammingDist (col y j) v) else d)

private def trial (U : (Fin n → Option A) → (Fin n → A))
    (T : Vector ((Fin m → A) × ℕ) n) (t : ℕ) : Grid m n A :=
  let rows := Vector.ofFn fun i : Fin m ↦
    U fun j ↦ if t < T[j.val].2 then none else some (T[j.val].1 i)
  fun p ↦ rows[p.1.val] p.2

/-- **Tensor decoder with shared column erasures.**
Let $R,C$ be decidable row and column codes of lengths $n,m$ over an alphabet with decidable
equality. Given a column decoder $D$, a row errors-and-erasures decoder $U$, and a natural
column-distance parameter $d$, decode each column of the received array once. Give an invalid
output penalty $d$; otherwise use the smaller of $d$ and twice its distance to the input.
For each integer $0\le t<d$, erase columns of penalty greater than $t$ in every row, and apply
$U$ to those rows. Among the resulting arrays satisfying both constituent codes, return one
of least cell Hamming distance to the received array. Return `none` if none passes.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§14.4, Exercise 14.1(1), p. 298, asks for efficient decoding of binary linear tensor codes below
half the product distance; the common-threshold decoder over a general alphabet is defined here.
-/
def decode (R : Set (Fin n → A)) (C : Set (Fin m → A)) [DecidablePred (· ∈ R)]
    [DecidablePred (· ∈ C)] (d : ℕ) (D : (Fin m → A) → (Fin m → A))
    (U : (Fin n → Option A) → (Fin n → A)) (y : Fin m × Fin n → A) : Option (Fin m × Fin n → A) :=
  let T := table C d D y
  let candidates := (List.range d).map (trial U T)
  (candidates.filter (fun x ↦ decide (valid R C x))).argmin (hammingDist y)

private lemma cells (x y : Grid m n A) :
    hammingDist x y = ∑ j, hammingDist (col x j) (col y j) := by
  simp only [hammingDist, card_filter, Fintype.sum_prod_type_right]

private lemma separated (R : Set (Fin n → A)) (C : Set (Fin m → A)) (d₁ d₂ : ℕ)
    (hr : ∀ a ∈ R, ∀ b ∈ R, a ≠ b → d₁ ≤ hammingDist a b)
    (hc : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → d₂ ≤ hammingDist a b) {x z : Grid m n A}
    (hx : valid R C x) (hz : valid R C z) (hne : x ≠ z) : d₁ * d₂ ≤ hammingDist x z := by
  obtain ⟨⟨i, j⟩, h⟩ := Function.ne_iff.mp hne
  have hd := hr _ (hx.1 i) _ (hz.1 i) (fun he ↦ h (congrFun he j))
  rw [cells]
  refine (Nat.mul_le_mul_right _ hd).trans ?_
  have hsum : hammingDist (row x i) (row z i) * d₂ =
      ∑ l, if x (i, l) ≠ z (i, l) then d₂ else 0 := by simp [sum_ite, hammingDist]
  rw [hsum]
  apply sum_le_sum; intro l _
  split_ifs with hne
  · exact hc _ (hx.2 l) _ (hz.2 l) (fun he ↦ hne (congrFun he i))
  · exact Nat.zero_le _

private lemma trial_cost (d b v : ℕ) (h : b ≤ d) :
    (∑ t ∈ range d, if t < b then 1 else v) = b + (d - b) * v := by
  have hf : (range d).filter (· < b) = range b := by ext t; simp; omega
  have hy := card_filter_add_card_filter_not (s := range d) (· < b)
  rw [hf, card_range, card_range] at hy
  rw [sum_ite, hf, sum_const, sum_const, card_range, nsmul_eq_mul, nsmul_eq_mul, mul_one]
  simp only [Nat.cast_id]
  rw [show ((range d).filter fun t ↦ ¬t < b).card = d - b by omega]

private lemma shared_trial (R : Set (Fin n → A)) (C : Set (Fin m → A)) [DecidablePred (· ∈ C)]
    (d₁ d₂ : ℕ) (D : (Fin m → A) → (Fin m → A)) (U : (Fin n → Option A) → (Fin n → A))
    (hc : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → d₂ ≤ hammingDist a b)
    (hD : ∀ c ∈ C, ∀ y, 2 * hammingDist y c < d₂ → D y = c)
    (hU : ∀ r ∈ R, ∀ y, (∑ i, penalty (r i) (y i)) < d₁ → U y = r)
    {x y : Grid m n A} (hx : valid R C x) (hxy : 2 * hammingDist y x < d₁ * d₂) :
    ∃ t ∈ range d₂, trial U (table C d₂ D y) t = x := by
  let T := table C d₂ D y
  let b (j : Fin n) := T[j.val].2
  let w (j : Fin n) := T[j.val].1
  have hb (j) : b j = if D (col y j) ∈ C then min d₂ (2 * hammingDist (col y j) (w j)) else d₂ := by
    simp [b, T, table, w]
  have hw (j) : w j = D (col y j) := by simp [w, T, table]
  let cost (t : ℕ) (j : Fin n) := if t < b j then 1 else if w j = col x j then 0 else 2
  have budget (j : Fin n) : (∑ t ∈ range d₂, cost t j) ≤ 2 * hammingDist (col y j) (col x j) := by
    have hcap : b j ≤ d₂ := by rw [hb]; split_ifs <;> omega
    rw [show (∑ t ∈ range d₂, cost t j) = _ from trial_cost d₂ (b j) _ hcap]
    by_cases he : w j = col x j
    · simp only [ite_eq_left he, Nat.mul_zero, Nat.add_zero]
      rw [hb, he, ← hw, ite_eq_left (he ▸ hx.2 j)]; omega
    · have hfar : d₂ ≤ 2 * hammingDist (col y j) (col x j) := by
        by_contra! h; exact he ((hw j).trans (hD _ (hx.2 j) _ h))
      rw [ite_eq_right he, hb]
      split_ifs with hv
      · have htri := (hc _ (by rwa [hw j]) _ (hx.2 j) he).trans
          (hammingDist_triangle (w j) (col y j) (col x j))
        rw [hammingDist_comm (w j)] at htri
        omega
      · omega
  have total : (∑ t ∈ range d₂, ∑ j, cost t j) < ∑ _ ∈ range d₂, d₁ := by
    rw [sum_comm, sum_const, card_range, nsmul_eq_mul, Nat.cast_id, Nat.mul_comm d₂]
    refine lt_of_le_of_lt (sum_le_sum fun j _ ↦ budget j) ?_
    rwa [← mul_sum, ← cells]
  obtain ⟨t, ht, hgood⟩ := exists_lt_of_sum_lt total
  refine ⟨t, ht, ?_⟩
  funext ⟨i, j⟩
  change (Vector.ofFn (fun i : Fin m ↦
    U fun l ↦ if t < b l then none else some (w l i)))[i.val] j = _
  rw [Vector.getElem_ofFn]
  apply congrFun (hU _ (hx.1 i) _ (lt_of_le_of_lt ?_ hgood)) j
  apply sum_le_sum; intro l _
  dsimp only [cost]
  split_ifs with he heq
  · rfl
  · simp [penalty, heq, row, col]
  · simp [penalty]; split_ifs <;> omega

/-- **One shared threshold recovers the entire tensor inside half the product distance.**
Consider row and column codes $R,C$ of lengths $n,m$ on an alphabet with decidable equality;
assume code membership is decidable. Distinct row codewords differ in at least $d_1$ positions
and distinct column codewords in at least $d_2$, for natural $d_1,d_2$. The column decoder $D$
returns the transmitted column whenever twice its Hamming error count is less than $d_2$.
The row decoder $U$ returns the transmitted row whenever twice its unerased errors plus its
erasures is less than $d_1$. For any transmitted array $x$ meeting both codes and received
array $y$ with $2d_H(y,x)<d_1d_2$, threshold decoding returns $x$. Distances count cells;
linearity is unnecessary.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§14.4, Exercise 14.1(1), p. 298, asks for efficient decoding of binary linear tensor codes below
half the product distance; correctness for arbitrary codes with the stated component decoders is
proved here; efficiency is not asserted. -/
theorem decode_correct (R : Set (Fin n → A)) (C : Set (Fin m → A)) [DecidablePred (· ∈ R)]
    [DecidablePred (· ∈ C)] (d₁ d₂ : ℕ) (D : (Fin m → A) → (Fin m → A))
    (U : (Fin n → Option A) → (Fin n → A))
    (hr : ∀ a ∈ R, ∀ b ∈ R, a ≠ b → d₁ ≤ hammingDist a b)
    (hc : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → d₂ ≤ hammingDist a b)
    (hD : ∀ c ∈ C, ∀ y, 2 * hammingDist y c < d₂ → D y = c)
    (hU : ∀ r ∈ R, ∀ y,
      (∑ i, (y i).elim 1 (fun a ↦ if a = r i then 0 else 2)) < d₁ → U y = r)
    {x y : Fin m × Fin n → A} (hxR : ∀ i, (fun j ↦ x (i, j)) ∈ R)
    (hxC : ∀ j, (fun i ↦ x (i, j)) ∈ C) (hxy : 2 * hammingDist y x < d₁ * d₂) :
    decode R C d₂ D U y = some x := by
  let L := ((List.range d₂).map (trial U (table C d₂ D y))).filter (fun z ↦ decide (valid R C z))
  have hmem : x ∈ L := by
    obtain ⟨t, ht, he⟩ := shared_trial R C d₁ d₂ D U hc hD hU ⟨hxR, hxC⟩ hxy
    exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨t, List.mem_range.mpr (mem_range.mp ht), he⟩,
      decide_eq_true ⟨hxR, hxC⟩⟩
  change L.argmin (hammingDist y) = _
  cases h : L.argmin (hammingDist y) with
  | none => exact False.elim (by rw [List.argmin_eq_none.mp h] at hmem; simp at hmem)
  | some z =>
    have hz : z ∈ L.argmin (hammingDist y) := by simp [h]
    have hv := of_decide_eq_true (List.mem_filter.mp (List.argmin_mem hz)).2
    have hnear := List.le_of_mem_argmin hmem hz
    by_contra hne
    have hdist := separated R C d₁ d₂ hr hc ⟨hxR, hxC⟩ hv (show x ≠ z by rintro rfl; simp at hne)
    have htri := hammingDist_triangle x y z
    rw [hammingDist_comm x y] at htri
    omega

end Cslib.CodingTheory.TensorReliability
