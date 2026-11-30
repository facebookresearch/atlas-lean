/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Additive.IrrationalStepProgressions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An interval and a later irrational-step progression avoiding the naturals

For $n \ge 3$ and $m \ge 0$, take the first $n$ nonnegative integers and the $m+1$ terms of
an arithmetic progression with positive irrational step $d$ and start $x > n - 1$. If every
term of the progression avoids the natural numbers, the union is not sum-dominant. The count
also handles one- and two-term progressions, which Section 3 handles separately.

## References

* Manish Kumar, Mohan, and Ram Krishna Pandey, *The Union of Two Arithmetic Progressions with
  Different Common Differences Is Not an MSTD Set*, INTEGERS 26 (2026), Article A58, pp. 1–24,
  Lemma 7, pp. 10–11, using (1) and (2) on p. 4.
  https://math.colgate.edu/~integers/aa58/aa58.pdf
* The cross-difference injectivity argument follows `evalStep_injective` in
  `MathlibExt.Combinatorics.Additive.IrrationalStepProgressions`. The count uses the same
  decomposition as `sum_card_le` and `signed_card_le` in
  `MathlibExt.Combinatorics.Additive.UnionTwoAPNotMSTDNotIsMSTDSetIntervalAPOverlapLargeDiff`.
-/

namespace MetaMathlibExt

open scoped Pointwise

private theorem crossDifference_injective (x : ℝ) {d : ℝ} (hd : Irrational d) :
    Function.Injective (fun p : ℕ × ℕ => x + p.2 * d - p.1) := by
  intro p q heq
  change x + (p.2 : ℝ) * d - p.1 = x + (q.2 : ℝ) * d - q.1 at heq
  have hj : p.2 = q.2 := by
    by_contra hne
    have hsub : (p.2 : ℤ) - (q.2 : ℤ) ≠ 0 :=
      sub_ne_zero.mpr (fun h => hne (Int.ofNat.inj h))
    apply (hd.intCast_mul hsub).ne_int ((p.1 : ℤ) - (q.1 : ℤ))
    push_cast
    rw [sub_mul]
    linarith only [heq]
  refine Prod.ext ?_ hj
  exact_mod_cast (show (p.1 : ℝ) = q.1 by rw [hj] at heq; linarith)

private theorem card_add_intervalAP_union_le (n m : ℕ) (x d : ℝ) (hd : d ≠ 0) :
    ((realIntervalSet n ∪ realAPSet x m d) + (realIntervalSet n ∪ realAPSet x m d)).card ≤
      (2 * n - 1) + n * (m + 1) + (2 * m + 1) := by
  classical
  let I := realIntervalSet n
  let J := realAPSet x m d
  have hI : I + I ⊆ realIntervalSet (2 * n - 1) := by
    intro z hz
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hz
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb
    have hi' := Finset.mem_range.mp hi
    have hj' := Finset.mem_range.mp hj
    exact Finset.mem_image.mpr ⟨i + j, Finset.mem_range.mpr (by omega), Nat.cast_add i j⟩
  have hJ : J + J ⊆ realAPSet (2 * x) (2 * m) d := by
    intro z hz
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hz
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb
    have hi' := Finset.mem_range.mp hi
    have hj' := Finset.mem_range.mp hj
    exact Finset.mem_image.mpr ⟨i + j, Finset.mem_range.mpr (by omega), by push_cast; ring⟩
  have hsum : (I ∪ J) + (I ∪ J) ⊆ ((I + I) ∪ (I + J)) ∪ (J + J) := by
    intro z hz
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hz
    rcases Finset.mem_union.mp ha with ha | ha <;> rcases Finset.mem_union.mp hb with hb | hb
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.add_mem_add ha hb))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.add_mem_add ha hb))
    · rw [add_comm a b]
      exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.add_mem_add hb ha))
    · exact Finset.mem_union_right _ (Finset.add_mem_add ha hb)
  have hII := (Finset.card_le_card hI).trans_eq (card_realIntervalSet _)
  have hJJ := (Finset.card_le_card hJ).trans_eq (card_realAPSet _ _ hd)
  have hIJ : (I + J).card ≤ n * (m + 1) :=
    (Finset.card_add_le (s := I) (t := J)).trans_eq (congrArg₂ (· * ·) (card_realIntervalSet n)
      (card_realAPSet x m hd))
  have := Finset.card_le_card hsum
  have := Finset.card_union_le (I + I) (I + J)
  have := Finset.card_union_le ((I + I) ∪ (I + J)) (J + J)
  change ((I ∪ J) + (I ∪ J)).card ≤ _
  omega

-- Count the given positive differences, their negatives, and zero.
private theorem two_mul_card_add_one_le_card_sub (A S : Finset ℝ) (hzero : 0 ∈ A)
    (hS : S ⊆ A - A) (hpos : ∀ z ∈ S, 0 < z) :
    2 * S.card + 1 ≤ (A - A).card := by
  classical
  have hdisj : Disjoint S (-S) := by
    rw [Finset.disjoint_left]
    intro z hz hneg
    exact (not_lt_of_ge (neg_nonpos.mpr (hpos z hz).le)) (hpos _ (Finset.mem_neg'.mp hneg))
  have h0 : 0 ∉ S ∪ -S := by
    simpa only [Finset.mem_union, Finset.mem_neg', neg_zero, or_self] using
      (fun h : 0 ∈ S => (lt_irrefl 0 (hpos 0 h)))
  have hsub : insert 0 (S ∪ -S) ⊆ A - A := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact Finset.mem_sub.mpr ⟨0, hzero, 0, hzero, sub_self _⟩
    rcases Finset.mem_union.mp hz with hz | hz
    · exact hS hz
    · obtain ⟨a, ha, b, hb, hab⟩ := Finset.mem_sub.mp (hS (Finset.mem_neg'.mp hz))
      exact Finset.mem_sub.mpr ⟨b, hb, a, ha, by linarith⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem h0, Finset.card_union_of_disjoint hdisj,
    Finset.card_neg] at hcard
  omega

/-- **Interval plus irrational-step progression avoiding the naturals is not MSTD.** Let
$I_n = \{0, 1, \dots, n - 1\}$ and $J(x, m, d) = \{x + id : i = 0, 1, \dots, m\}$, as finite
sets of reals. Let $n \ge 3$ and $m$ be natural numbers, $d$ a positive irrational real number
and $x > n - 1$ a real number such that none of $x + id$ for $i = 0, 1, \dots, m$ is a natural
number. Then $I_n \cup J(x, m, d)$ is not an MSTD set.

Source: Manish Kumar, Mohan, and Ram Krishna Pandey, *The Union of Two Arithmetic Progressions
with Different Common Differences Is Not an MSTD Set*, INTEGERS 26 (2026), Article A58, Lemma 7
(`integers-2026-A58-lem-7`). -/
public theorem not_isMSTDSet_intervalAP_irrational_of_forall_not_nat (n m : ℕ) (x d : ℝ)
    (hn : 3 ≤ n) (hxN : x ∉ Set.range ((↑) : ℕ → ℝ))
    (hirr : Irrational d) (hd : 0 < d) (hx : (n : ℝ) - 1 < x)
    (hnat : ∀ i ≤ m, x + i * d ∉ Set.range ((↑) : ℕ → ℝ)) :
    ¬ IsMSTDSet (realIntervalSet n ∪ realAPSet x m d) := by
  classical
  let A := realIntervalSet n ∪ realAPSet x m d
  let P := (Finset.range (n - 1)).image fun i : ℕ => (i : ℝ) + 1
  let C := (Finset.range n ×ˢ Finset.range (m + 1)).image
    fun p : ℕ × ℕ => x + p.2 * d - p.1
  have memI (i : ℕ) (hi : i < n) : (i : ℝ) ∈ A :=
    Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩)
  have memJ (j : ℕ) (hj : j ≤ m) : x + j * d ∈ A :=
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (by omega), rfl⟩)
  have h0 : 0 ∈ A := by simpa using memI 0 (by omega)
  have hP : P.card = n - 1 := by
    rw [Finset.card_image_of_injective, Finset.card_range]
    intro i j heq
    exact_mod_cast (add_right_cancel heq : (i : ℝ) = j)
  have hC : C.card = n * (m + 1) := by
    rw [Finset.card_image_of_injective _ (crossDifference_injective x hirr), Finset.card_product,
      Finset.card_range, Finset.card_range]
  have hdisj : Disjoint P C := by
    rw [Finset.disjoint_left]
    intro z hzP hzC
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hzP
    obtain ⟨⟨i, j⟩, hij, heq⟩ := Finset.mem_image.mp hzC
    have hj := Finset.mem_range.mp (Finset.mem_product.mp hij).2
    have hnonNat : x + j * d ∉ Set.range ((↑) : ℕ → ℝ) := by
      cases j with
      | zero => simpa using hxN
      | succ j => exact hnat (j + 1) (by omega)
    refine hnonNat ⟨k + 1 + i, ?_⟩
    change x + (j : ℝ) * d - i = k + 1 at heq
    push_cast
    linarith
  have hsub : P ∪ C ⊆ A - A := by
    intro z hz
    rcases Finset.mem_union.mp hz with hz | hz
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
      have hi' := Finset.mem_range.mp hi
      exact Finset.mem_sub.mpr ⟨_, memI (i + 1) (by omega), 0, h0, by simp⟩
    · obtain ⟨⟨i, j⟩, hij, rfl⟩ := Finset.mem_image.mp hz
      have ⟨hi, hj⟩ := Finset.mem_product.mp hij
      exact Finset.mem_sub.mpr ⟨_, memJ j (by simpa using hj), _, memI i (Finset.mem_range.mp hi),
        rfl⟩
  have hpos : ∀ z ∈ P ∪ C, 0 < z := by
    intro z hz
    rcases Finset.mem_union.mp hz with hz | hz
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
      positivity
    · obtain ⟨⟨i, j⟩, hij, rfl⟩ := Finset.mem_image.mp hz
      have hi := Finset.mem_range.mp (Finset.mem_product.mp hij).1
      have hib : (i : ℝ) + 1 ≤ n := by exact_mod_cast (show i + 1 ≤ n by omega)
      have hjd : 0 ≤ (j : ℝ) * d := by positivity
      change 0 < x + (j : ℝ) * d - i
      linarith
  have hdiff := two_mul_card_add_one_le_card_sub A (P ∪ C) h0 hsub hpos
  rw [Finset.card_union_of_disjoint hdisj, hP, hC] at hdiff
  have hsum := card_add_intervalAP_union_le n m x d hd.ne'
  have hmul : 2 * m + 1 ≤ n * (m + 1) := calc
    2 * m + 1 ≤ 2 * (m + 1) := by omega
    _ ≤ n * (m + 1) := Nat.mul_le_mul_right (m + 1) (by omega)
  change ¬ (A - A).card < (A + A).card
  change (A + A).card ≤ _ at hsum
  omega

end MetaMathlibExt
