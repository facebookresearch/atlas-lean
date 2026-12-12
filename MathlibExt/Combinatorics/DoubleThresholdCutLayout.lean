/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Interval layouts observed through two-threshold cuts

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.4, random cuts, pp. 31–32. Vadhan counts expected crossings of a random cut. The
two-threshold distribution and its anchored layout identification are proved here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.DoubleThresholdCutLayout

/-- **Separation probability under an interval cut with two uniform endpoints.** For
positions in $[0,1)$ exactly one threshold must land in the gap between them. The two
thresholds are independent, and either one can be the threshold inside the gap.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.4, random cuts, pp. 31–32. Vadhan evaluates crossing probabilities for random cuts. This
interval-based separation law is defined here. -/
noncomputable def rate (x y : ℝ) := 2 * |x-y| * (1-|x-y|)

/-- **An anchored layout of labeled sites is determined up to simultaneous reflection.**
Place all points in the half-open unit interval and pin one named point to zero in both
layouts. All pair separation probabilities agree exactly when the layouts coincide or
all their positive positions sum to one with their partners, with zeros fixed. The statement
allows repeated sites and a position at one half, which is its own reflection.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.4, random cuts, pp. 31–32. Vadhan counts random cut crossings. The identifiability of the
anchored double-threshold layout is proved here. -/
theorem identify {I : Type*} (x y : I → ℝ) (o : I) (xo : x o = 0) (yo : y o = 0)
    (hx : ∀ i, 0 ≤ x i ∧ x i < 1) (hy : ∀ i, 0 ≤ y i ∧ y i < 1) :
    let rev := fun a b : ℝ ↦ a+b=1 ∨ (a=0 ∧ b=0)
    (∀ i j,rate (x i) (x j)=rate (y i) (y j)) ↔ x=y ∨ ∀ i,rev (x i) (y i) := by
  intro rev
  have roots a b c d : rate a b=rate c d ↔ |a-b|=|c-d| ∨ |a-b|+|c-d|=1 := by
    unfold rate; constructor
    · intro h; have t : (|a-b|-|c-d|)*(|a-b|+|c-d|-1)=0 := by linear_combination -h/2
      rcases mul_eq_zero.mp t with l|l
      · exact Or.inl (sub_eq_zero.mp l)
      · exact Or.inr (sub_eq_zero.mp l)
    · rintro (h|h); · rw [h]
      linear_combination 2*(|c-d|-|a-b|)*h
  constructor
  · intro all
    have single i : x i=y i ∨ x i+y i=1 := by
      have h := (roots ..).mp (all i o)
      simpa [xo,yo,abs_of_nonneg (hx i).1,abs_of_nonneg (hy i).1] using h
    by_cases same : x=y; · exact Or.inl same
    obtain ⟨j,jj⟩ := Function.ne_iff.mp same
    have mirror := (single j).resolve_left jj
    right; intro i; rcases single i with eq|e
    · by_cases zero : x i=0; · exact Or.inr ⟨zero,eq ▸ zero⟩
      left; have h := (roots ..).mp (all i j); rw [← eq] at h
      have a := hx i; have b := hx j; have c := hy j
      have test (u v w : ℝ) (pu : 0 < u) (au : u < 1) (pv : 0 ≤ v) (av : v < 1)
          (pw : 0 ≤ w) (aw : w < 1) (add : v+w=1) (ne : v≠w)
          (h : |u-v|=|u-w| ∨ |u-v|+|u-w|=1) : u+u=1 := by
        rw [abs_eq_max_neg,abs_eq_max_neg] at h
        rcases h with h|h <;> simp only [max_def] at h <;> split_ifs at h <;>
          first | linarith | exact (ne (by linarith)).elim
      rw [← eq]
      exact test _ _ _ (lt_of_le_of_ne a.1 (Ne.symm zero)) a.2 b.1 b.2 c.1 c.2 mirror jj h
    · exact Or.inl e
  · rintro (rfl|m) i j; · rfl
    apply (roots ..).mpr
    rcases m i with a|⟨a,b⟩ <;> rcases m j with c|⟨c,d⟩
    · left; exact abs_sub_comm (x i) (x j) ▸ congrArg abs (show x j-x i=y i-y j by linarith)
    · right; rw [c,d,sub_zero,sub_zero,abs_of_nonneg (hx i).1,abs_of_nonneg (hy i).1]; exact a
    · right; rw [a,b,zero_sub,zero_sub,abs_neg,abs_neg,abs_of_nonneg (hx j).1,
        abs_of_nonneg (hy j).1]; exact c
    · left; rw [a,b,c,d]

end MathlibExt.Combinatorics.DoubleThresholdCutLayout
