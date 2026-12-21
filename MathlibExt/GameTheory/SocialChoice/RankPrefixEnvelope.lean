/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Max
import Mathlib.Tactic

/-! # Uniform comparisons over positional scoring rules -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.RankPrefixEnvelope

open Finset

/-- **Margin of a positional score rule.** Let $m+1$ be the number of actual ranks (starting
at zero). For each rank $i$ let $h_i$ be the weighted count of the first candidate there minus
the count of the second. The score margin is $\sum_i a_i h_i$. Inputs may be real; for complete
ballots the count differences $h_i$ sum to zero across ranks.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §13.6, p. 222, defines positional voting by a
nonincreasing vector of points. This rank-histogram notation is defined here. -/
def margin (n : ℕ) (h a : ℕ → ℝ) := ∑ i ∈ range (n + 1), a i * h i

/-- **Cumulative rank difference.** Sum the weighted rank-count differences from rank zero
through rank $j$, including both endpoints. This is the margin under approval of the top
$j+1$ ranks.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §13.6, p. 222, defines positional scores. This
particular cutoff notation is defined here. -/
def pref (h : ℕ → ℝ) (j : ℕ) := ∑ i ∈ range (j + 1), h i

private theorem telescope (n : ℕ) (h a : ℕ → ℝ) :
    margin n h a = a n * pref h n + ∑ j ∈ range n, (a j - a (j + 1)) * pref h j := by
  induction n with
  | zero => simp [margin, pref]
  | succ n ih =>
    have next : margin (n + 1) h a = margin n h a + a (n + 1) * h (n + 1) := sum_range_succ ..
    have P : pref h (n + 1) = pref h n + h (n + 1) := sum_range_succ ..
    rw [next, ih, P, sum_range_succ]; ring

/-- **Every normalized positional margin is a convex average of prefixes.** With ranks
zero through $n$, assume the top score is one, the last score zero, and scores do not rise
between adjacent used ranks. The weight on prefix $j<n$ is exactly $a_j-a_{j+1}$. Those
weights are nonnegative, sum to one, and reconstruct the positional margin. Conversely
every probability vector on the $n$ cutoffs gives a normalized nonincreasing score rule
by assigning to each rank the sum of weights on cutoffs at or below which it is included.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §13.6, p. 222, gives the positional score rule.
The normalized convex representation and converse realization are proved here. -/
theorem representation (n : ℕ) (h : ℕ → ℝ) :
    (∀ a : ℕ → ℝ, a 0=1 → a n=0 → (∀ j < n, a (j + 1) ≤ a j) →
      (∀ j < n, 0 ≤ a j - a (j + 1)) ∧ (∑ j ∈ range n, (a j - a (j + 1)))=1 ∧
        margin n h a = ∑ j ∈ range n, (a j - a (j + 1)) * pref h j) ∧
    ∀ w : ℕ → ℝ, (∀ j < n, 0 ≤ w j) → (∑ j ∈ range n, w j)=1 →
      ∃ a : ℕ → ℝ, a 0=1 ∧ a n=0 ∧ (∀ j < n, a (j + 1) ≤ a j) ∧
        (∀ j < n, a j - a (j + 1)=w j) ∧ margin n h a = ∑ j ∈ range n, w j * pref h j := by
  have drops (a : ℕ → ℝ) (k : ℕ) : (∑ j ∈ range k, (a j - a (j + 1)))=a 0 - a k := by
    induction k with
    | zero => simp
    | succ k ih => rw [sum_range_succ, ih]; ring
  constructor
  · intro a top bot monotone
    exact ⟨fun j hj => sub_nonneg.mpr (monotone j hj), by rw [drops, top, bot]; norm_num,
      by rw [telescope, bot, zero_mul, zero_add]⟩
  · intro w nn mass; let a := fun j => 1-∑ i ∈ range j, w i
    have d (j) : a j - a (j + 1)=w j := by dsimp [a]; rw [sum_range_succ]; ring
    have bot : a n=0 := by dsimp [a]; rw [mass, sub_self]
    refine ⟨a, by simp [a], bot, fun j hj => by linarith [d j, nn j hj], fun j _ => d j, ?_⟩
    rw [telescope, bot, zero_mul, zero_add]; simp_rw [d]

/-- **Sharp score envelope.** In an election with $n+1$ ranks, fix the real histogram
differences of two candidates, and let indices $l,u<n$ be supplied at which the proper prefix
sums $\mathrm{pref}_j$, $0\le j<n$, are least and greatest. Then the margins over normalized
nonincreasing rules form exactly the interval $[\mathrm{pref}_l,\mathrm{pref}_u]$, and every
intermediate margin is attained by mixing the two cutoff rules at $l$ and $u$. Only proper
prefixes occur: the full prefix through rank $n$ need not be a margin.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §13.6, p. 222, describes positional methods. The
extremal rules and the full interval are proved here. -/
theorem attainable (n : ℕ) (h : ℕ → ℝ) (l u : ℕ) (hl : l < n) (hu : u < n)
    (extrema : ∀ j < n, pref h l ≤ pref h j ∧ pref h j ≤ pref h u) :
    let P := {z : ℝ | ∃ a, a 0=1 ∧ a n=0 ∧ (∀ j < n, a (j + 1) ≤ a j) ∧ margin n h a=z}
    P = Set.Icc (pref h l) (pref h u) := by
  intro P; ext z; constructor
  · rintro ⟨a, top, bot, monotone, rfl⟩
    obtain ⟨nonneg, mass, eq⟩ := (representation n h).1 a top bot monotone
    have lo := sum_le_sum (s := range n) (fun j hj => mul_le_mul_of_nonneg_left
      (extrema j (mem_range.mp hj)).1 (nonneg j (mem_range.mp hj)))
    have hi := sum_le_sum (s := range n) (fun j hj => mul_le_mul_of_nonneg_left
      (extrema j (mem_range.mp hj)).2 (nonneg j (mem_range.mp hj)))
    rw [← sum_mul, mass, one_mul] at lo hi; rw [eq]; exact ⟨lo, hi⟩
  · rintro ⟨low, high⟩
    let L := pref h l; let H := pref h u
    have mix : ∃ t ∈ Set.Icc (0 : ℝ) 1, z=t * L + (1 - t) * H := by
      by_cases eq : L=H
      · exact ⟨1, by constructor <;> norm_num, by
          change L ≤ z at low; change z ≤ H at high; linarith⟩
      · have pos : 0 < H - L := sub_pos.mpr ((extrema l hl).2.lt_of_ne eq)
        refine ⟨(H - z) / (H - L),⟨div_nonneg (sub_nonneg.mpr high) pos.le,
          (div_le_one pos).2 (by linarith)⟩, ?_⟩
        field_simp; ring
    obtain ⟨t, ht, eq⟩ := mix
    let w := fun j : ℕ => (if j=l then t else 0) + (if j=u then 1 - t else 0)
    have pos (j) : 0 ≤ w j := by dsimp [w]; split_ifs <;> linarith [ht.1, ht.2]
    have mass : (∑ j ∈ range n, w j)=1 := by simp [w, sum_add_distrib, hl, hu]
    obtain ⟨a, top, bot, mono, _, val⟩ := (representation n h).2 w (fun j _ => pos j) mass
    refine ⟨a, top, bot, mono, ?_⟩
    rw [val]; simp [w, add_mul, sum_add_distrib, sum_ite_eq', hl, hu, ite_mul] at *; linarith

end MathlibExt.GameTheory.RankPrefixEnvelope
