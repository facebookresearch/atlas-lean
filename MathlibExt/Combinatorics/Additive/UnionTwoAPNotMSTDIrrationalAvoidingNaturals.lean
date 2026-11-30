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
import MathlibExt.Combinatorics.Additive.UnionTwoAPNotMSTDNotIsMSTDSetIntervalAPOverlapLargeDiff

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
  `MathlibExt.Combinatorics.Additive.IrrationalStepProgressions`. For the sumset and difference-set
  bounds, we use `sum_card_le` and `signed_card_le` from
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
  have hdiff := signed_card_le A (P ∪ C) h0 hsub hpos
  rw [Finset.card_union_of_disjoint hdisj, hP, hC] at hdiff
  have hsum := sum_card_le n m x d
  have hmul : 2 * m + 1 ≤ n * (m + 1) := calc
    2 * m + 1 ≤ 2 * (m + 1) := by omega
    _ ≤ n * (m + 1) := Nat.mul_le_mul_right (m + 1) (by omega)
  change ¬ (A - A).card < (A + A).card
  change (A + A).card ≤ _ at hsum
  omega

end MetaMathlibExt
