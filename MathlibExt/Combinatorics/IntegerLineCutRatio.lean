/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Dist
import Mathlib.Tactic

/-!
# Demand-weighted rounding of line distances

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.1.3, edge expansion and Theorem 4.14, pp. 88–89; §2.3.4, Definition 2.37, p. 31. Vadhan relates
expansion to edge cuts. This finite comparison of two edge tables, including zero-demand
thresholds and attainment by cuts, is derived here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.IntegerLineCutRatio
open Finset
variable {V E : Type*} [Fintype E]

/-- **Separated weight.** For a finite edge list and Boolean side labels, sum the natural
weights on edges with different endpoint labels. Edge orientation does not affect this sum,
and self-loops have no influence.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.1.3, edge expansion and Theorem 4.14, pp. 88–89; §2.3.4, Definition 2.37, p. 31. Vadhan counts
edges across a cut. This notation permits nonnegative integer weights. -/
def cut (a b : E → V) (w : E → ℕ) (side : V → Bool) :=
  ∑ e, if side (a e)=side (b e) then 0 else w e

/-- **Weighted line length.** Place each vertex at a nonnegative integer, allowing ties.
Multiply each edge weight by the distance between its endpoint labels and sum. We may use
different weights on the same list for capacities and demands, with zero for absent edges.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.1.3, edge expansion and Theorem 4.14, pp. 88–89; §2.3.4, Definition 2.37, p. 31. The source
measures cut boundaries. The comparison with a line-valued labeling is made here. -/
def length (a b : E → V) (w : E → ℕ) (f : V → ℕ) := ∑ e,w e*Nat.dist (f (a e)) (f (b e))

private theorem decompose (a b : E → V) (w : E → ℕ) (f : V → ℕ) (N : ℕ) (bd : ∀ v, f v ≤ N) :
    length a b w f = ∑ t ∈ range N, cut a b w (fun v ↦ decide (t < f v)) := by
  have count (i j : ℕ) (hi : i ≤ N) (hj : j ≤ N) :
      Nat.dist i j = #{t ∈ range N | decide (t < i) ≠ decide (t < j)} := by
    have aux (x y : ℕ) (h : x ≤ y) (le : y ≤ N) :
        (range N).filter (fun t ↦ decide (t < x) ≠ decide (t < y)) = range y \ range x := by
      ext t; simp only [mem_filter,mem_range,mem_sdiff,ne_eq,decide_eq_decide]; omega
    rcases le_total i j with h|h
    · rw [aux i j h hj,card_sdiff_of_subset (range_mono h),card_range,card_range,
        Nat.dist_eq_sub_of_le h]
    · have flip : (range N).filter (fun t ↦ decide (t < i) ≠ decide (t < j)) =
          (range N).filter (fun t ↦ decide (t < j) ≠ decide (t < i)) := by
        ext t; simp only [mem_filter]; exact and_congr_right fun _ ↦ ne_comm
      rw [Nat.dist_comm,flip,aux j i h hi,card_sdiff_of_subset (range_mono h),card_range,card_range,
        Nat.dist_eq_sub_of_le h]
  unfold length cut; rw [sum_comm]; apply sum_congr rfl; intro e _
  rw [count _ _ (bd _) (bd _),card_filter]; rw [mul_sum]; apply sum_congr rfl; intro t _
  split_ifs <;> simp_all

/-- **A threshold attains the line's ratio or improves it.** Take a finite edge list with
endpoint maps $a, b$, nonnegative integer capacities $c$ and demands $d$, and a labeling $f$ of
the vertices by integers in $\{0, \dots, N\}$ whose demand length is positive. Then some
threshold $t$ with $0 \le t < N$, with shore $\{v \mid t < f(v)\}$, separates positive demand
and satisfies $\mathrm{cut}_c \cdot \mathrm{length}_d(f) \le \mathrm{cut}_d \cdot
\mathrm{length}_c(f)$, so its capacity-to-demand ratio does not exceed that of $f$. Conversely,
for every Boolean side assignment and every nonnegative integer weight, the zero-one labeling
of the sides has length equal to the cut weight.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.1.3, edge expansion and Theorem 4.14, pp. 88–89; §2.3.4, Definition 2.37, p. 31. Vadhan gives
a spectral criterion for boundary expansion. This rounding proof compares arbitrary capacity and
demand weights on the same edge universe. -/
theorem round (a b : E → V) (c d : E → ℕ) (f : V → ℕ) (N : ℕ) (bd : ∀ v, f v ≤ N)
    (pos : 0 < length a b d f) :
    (∃ t ∈ range N, let side := fun v ↦ decide (t < f v)
      0 < cut a b d side ∧ cut a b c side*length a b d f ≤ cut a b d side*length a b c f) ∧
      ∀ side : V → Bool, ∀ w : E → ℕ,
        length a b w (fun v ↦ (side v).toNat) = cut a b w side := by
  let C := fun t ↦ cut a b c (fun v ↦ decide (t < f v))
  let D := fun t ↦ cut a b d (fun v ↦ decide (t < f v))
  have ec := decompose a b c f N bd; have ed := decompose a b d f N bd
  change length a b c f = ∑ t ∈ range N,C t at ec; change length a b d f = ∑ t ∈ range N,D t at ed
  constructor
  · by_contra! no
    obtain ⟨t,ht,h⟩ : ∃ t ∈ range N, 0 < D t := by
      by_contra! none
      have z := sum_eq_zero (s := range N) (f := D) (fun i hi ↦ Nat.eq_zero_of_le_zero (none i hi))
      omega
    have strict t (ht : t ∈ range N) (p : 0 < D t) : D t*length a b c f < C t*length a b d f :=
      lt_of_not_ge (fun bad ↦ no t ht ⟨p,bad⟩)
    have all t (ht : t ∈ range N) : D t*length a b c f ≤ C t*length a b d f := by
      by_cases p : 0 < D t
      · exact (strict t ht p).le
      · simp [Nat.eq_zero_of_not_pos p]
    have bad := sum_lt_sum all ⟨t,ht,strict t ht h⟩; rw [← sum_mul,← sum_mul,← ec,← ed] at bad
    nlinarith
  · intro side w; unfold length cut; apply sum_congr rfl; intro e _
    cases h : side (a e) <;> cases k : side (b e) <;> simp [Nat.dist,h,k]

end MathlibExt.Combinatorics.IntegerLineCutRatio
