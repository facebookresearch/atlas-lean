/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic

/-!
# Common rank windows under equal retention

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definition 6.2, p. 169. Vadhan defines variation by the largest event discrepancy. The
equal-retention score tables and their simultaneous window representation are defined and proved
here.
-/

@[expose] public section

namespace MathlibExt.Probability.RankWindowBalancedRetention

/-- **A common window sliding by one rank.**
For a start $l$, width $k$ and interpolation fraction $t$, take a mixture of the
indicators of the adjacent half-open windows $[l,l+k)$ and $[l+1,l+1+k)$, giving the
second weight $t$. For $0≤t≤1$, only the two boundary ranks can be partly retained.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definition 6.2, p. 169. Vadhan defines a distinguishing event. This fractional mask on an
ordered roster is defined here. -/
def mask (k l : ℕ) (t : ℝ) (i : ℕ) : ℝ :=
  (1-t)*(if i ∈ Finset.Ico l (l+k) then 1 else 0) +
    t*(if i ∈ Finset.Ico (l+1) (l+1+k) then 1 else 0)

private def band (k l i : ℕ) : ℝ := if i ∈ Finset.Ico l (l+k) then 1 else 0

private theorem mass {n k l : ℕ} (fit : l + k ≤ n) :
    ∑ i ∈ Finset.range n, band k l i = (k:ℝ) := by
  unfold band; rw [Finset.sum_boole,Finset.filter_mem_eq_inter]
  have sub : Finset.Ico l (l+k) ⊆ Finset.range n := by
    intro i hi; simp only [Finset.mem_Ico] at hi; exact Finset.mem_range.mpr (by omega)
  rw [Finset.inter_eq_right.mpr sub,Nat.card_Ico]; simp

private theorem bounds {n k : ℕ} (hk : k ≤ n) (a x : ℕ → ℝ) (sorted : Monotone a)
    (box : ∀ i < n, x i ∈ Set.Icc 0 1) (total : ∑ i ∈ Finset.range n, x i = (k : ℝ)) :
    (∑ i ∈ Finset.range n,band k 0 i*a i) ≤ ∑ i ∈ Finset.range n,x i*a i ∧
    (∑ i ∈ Finset.range n,x i*a i) ≤ ∑ i ∈ Finset.range n,band k (n-k) i*a i := by
  have compare (u v : ℕ → ℝ) (c : ℝ) (bal : ∑ i ∈ Finset.range n,u i =
      ∑ i ∈ Finset.range n,v i) (sign : ∀ i<n,0 ≤ (v i-u i)*(a i-c)) :
      (∑ i ∈ Finset.range n,u i*a i) ≤ ∑ i ∈ Finset.range n,v i*a i := by
    have point (i) (hi : i ∈ Finset.range n) : u i*a i+v i*c ≤ v i*a i+u i*c := by
      nlinarith only [sign i (Finset.mem_range.mp hi)]
    have sum := Finset.sum_le_sum point
    simp only [Finset.sum_add_distrib,← Finset.sum_mul,bal] at sum
    linarith
  constructor
  · apply compare _ _ (a k) ((mass (by omega : 0+k≤n)).trans total.symm)
    intro i hi; by_cases e : i < k
    · have u := (box i hi).2
      rw [show band k 0 i = 1 by simp [band,e]]
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (sub_nonpos.mpr (sorted e.le))
    · have u := (box i hi).1
      rw [show band k 0 i = 0 by simp [band,e], sub_zero]
      exact mul_nonneg u (sub_nonneg.mpr (sorted (by omega)))
  · apply compare _ _ (a (n-k)) (total.trans (mass (by omega : n-k+k ≤ n)).symm)
    intro i hi; by_cases e : n-k ≤ i
    · have u := (box i hi).2
      rw [show band k (n-k) i = 1 by simp [band,e,show i<n-k+k by omega]]
      exact mul_nonneg (sub_nonneg.mpr u) (sub_nonneg.mpr (sorted e))
    · have u := (box i hi).1
      have z : band k (n-k) i = 0 := by simp [band,e]
      rw [z, zero_sub]
      exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr u)
        (sub_nonpos.mpr (sorted (by omega : i ≤ n-k)))

private theorem bracket (m : ℕ) (f : ℕ → ℝ) (z : ℝ) (low : f 0 ≤ z) (high : z ≤ f (m + 1)) :
    ∃ l ≤ m, f l ≤ z ∧ z ≤ f (l+1) := by
  induction m with
  | zero => exact ⟨0,le_rfl,low,high⟩
  | succ m ih =>
    by_cases b : z ≤ f (m+1)
    · obtain ⟨l,h,a,b⟩ := ih b; exact ⟨l,by omega,a,b⟩
    · exact ⟨m+1,le_rfl,le_of_not_ge b,high⟩

/-- **One contiguous sliding window reproduces all banks' combined score.**
Take a finite collection of banks, each with $n$ ordered ranks and nondecreasing real
scores. Retain exactly $k$ units in each bank, where $0<k<n$, using arbitrary fractions
between zero and one at each rank. There exists one shared start and interpolation
fraction: applying that same sliding window to every bank preserves both the quota and
the combined score. This does not require preserving each bank's score separately.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definition 6.2, p. 169. Vadhan defines statistical distance by event probabilities. The
equal-mass window representation is proved here. -/
theorem compress {I : Type*} [Fintype I] (n k : ℕ) (_pos : 0 < k) (lt : k < n)
    (a x : I → ℕ → ℝ) (sorted : ∀ j, Monotone (a j))
    (box : ∀ j i, i < n → x j i ∈ Set.Icc 0 1) (quota : ∀ j, ∑ i ∈ Finset.range n, x j i = (k :
        ℝ)) :
    ∃ l < n-k, ∃ t ∈ Set.Icc (0:ℝ) 1, (∑ i ∈ Finset.range n,mask k l t i) = k ∧
      (∑ j,∑ i ∈ Finset.range n, mask k l t i * a j i) = ∑ j,∑ i ∈ Finset.range n,x j i * a j i
          := by
  let f := fun l ↦ ∑ j,∑ i ∈ Finset.range n,band k l i*a j i
  let z := ∑ j,∑ i ∈ Finset.range n,x j i*a j i
  have lo : f 0 ≤ z := Finset.sum_le_sum (fun j _ ↦ (bounds lt.le _ _ (sorted j) (box j) (quota
      j)).1)
  have up : z ≤ f (n-k) := Finset.sum_le_sum (fun j _ ↦ (bounds lt.le _ _ (sorted j) (box j)
      (quota j)).2)
  obtain ⟨l,hl,one,two⟩ := bracket (n-k-1) f z lo (by simpa only [show n-k-1+1=n-k by omega]
      using up)
  have existsMix : ∃ t ∈ Set.Icc (0:ℝ) 1, (1-t)*f l + t*f (l+1) = z := by
    by_cases e : f l = f (l+1)
    · exact ⟨0,⟨le_rfl,zero_le_one⟩,by rw [e] at one ⊢; linarith⟩
    · have d : 0 < f (l+1)-f l := by rcases lt_or_gt_of_ne e with h | h <;> linarith
      refine ⟨(z-f l)/(f (l+1)-f l),⟨div_nonneg (sub_nonneg.mpr one) d.le,
        (div_le_one d).2 (by linarith)⟩,?_⟩; field_simp [d.ne']; ring
  obtain ⟨t,ht,mix⟩ := existsMix
  refine ⟨l,by omega,t,ht,?_,?_⟩
  · change (∑ i ∈ Finset.range n, ((1-t)*band k l i+t*band k (l+1) i)) = _
    rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,mass (by omega : l+k≤n),
      mass (by omega : l+1+k≤n)]; ring
  · calc
      _ = ∑ j,∑ i ∈ Finset.range n, ((1-t)*(band k l i*a j i)+t*(band k (l+1) i*a j i)) := by
        apply Finset.sum_congr rfl; intro j _; apply Finset.sum_congr rfl; intro i _
        change ((1-t)*band k l i+t*band k (l+1) i)*a j i = _; ring
      _ = _ := by simp only [Finset.sum_add_distrib,← Finset.mul_sum]; exact mix

end MathlibExt.Probability.RankWindowBalancedRetention
