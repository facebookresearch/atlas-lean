/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Calibrating a noisy checkerboard swap pilot

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, binary words and coordinate errors, pp. 132–134; §3.5.4, variance, pp. 68–69. Vadhan uses
indexed words and computes variances. The disjoint-swap observation, alternating contrast and
joint calibration are proved here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.CheckerboardSwapReadNoise
open Finset

/-- **Expected site discrepancy on an alternating pilot.** Under disjoint adjacent
swaps, the endpoint mark at a site is the sum of the two incident edge indicators. Missing
edges are encoded by zero weights at the two boundaries. A symmetric independent read error
of probability $q$ then complements the site mark.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, binary words and coordinate errors, pp. 132–134; §3.5.4, variance, pp. 68–69. Vadhan
discusses binary word errors. This checkerboard measurement with swaps and read noise is defined
here. -/
def mean (q : ℝ) (s : ℕ → ℝ) (i : ℕ) := q+(1-2*q)*(s i+s (i+1))

/-- **Alternating-contrast variance separates read noise from random disjoint swaps.**
On a nonempty finite path each realized swap marks both endpoints, so its contribution to
the alternating contrast cancels. Conditional on the swaps, the independent read errors
have site variance $q(1-q)$, independent of each mark. With noise below one half the contrast
variance identifies $q$; then the site means recover every edge marginal starting from the
zero boundary. No independence among the swaps is needed. Means alone can be ambiguous.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, binary words and coordinate errors, pp. 132–134; §3.5.4, variance, pp. 68–69. Vadhan
computes variances of independent observations. The cancellation, identification and two-site
ambiguity for this pilot are proved here. -/
theorem identify (n : ℕ) (nonempty : 0 < n) (q r : ℝ) (qn : q < 1 / 2) (rn : r < 1 / 2)
    (s t : ℕ → ℝ) (left : s 0 = 0 ∧ t 0 = 0) :
    let sign := fun i : ℕ ↦ (-1:ℝ)^i
    (∀ x : ℕ → ℝ,x 0=0 → x n=0 → (∑ i ∈ range n,sign i*(x i+x (i+1)))=0) ∧
      (∀ C : ℕ → ℕ → ℝ,(∀ i j,i<n → j<n → C i j=if i=j then q*(1-q) else 0) →
        (∑ i ∈ range n,∑ j ∈ range n,sign i*sign j*C i j)=n*q*(1-q)) ∧
      ((n*q*(1-q)=n*r*(1-r) ∧ ∀ i,i < n → mean q s i=mean r t i) ↔
        q=r ∧ ∀ i,i ≤ n → s i=t i) ∧
      ∃ u v : ℕ → ℝ,u 0=0 ∧ v 0=0 ∧ u 2=0 ∧ v 2=0 ∧ u 1≠v 1 ∧
        ∀ i,i < 2 → mean 0 u i=mean (1/4) v i := by
  intro sign
  have sq i : sign i*sign i=1 := by dsimp [sign]; rw [← mul_pow]; norm_num
  refine ⟨?_,?_,⟨?_,?_⟩,?_⟩
  · intro x a b; have step i : sign i*(x i+x (i+1))=sign i*x i-sign (i+1)*x (i+1) := by
      dsimp [sign]; rw [pow_succ]; ring
    simp_rw [step]; rw [sum_range_sub',a,b,mul_zero,mul_zero,sub_zero]
  · intro C cov; have row i (hi : i<n) : (∑ j ∈ range n,sign i*sign j*C i j)=q*(1-q) := by
      have eq j (hj : j∈range n) : sign i*sign j*C i j=if i=j then q*(1-q) else 0 := by
        rw [cov i j hi (mem_range.mp hj)]; split_ifs with h; · subst j; rw [sq,one_mul]
        ring
      rw [sum_congr rfl eq]; simp [hi]
    rw [sum_congr rfl (fun i h ↦ row i (mem_range.mp h)),sum_const,card_range,nsmul_eq_mul]; ring
  · rintro ⟨var,ms⟩; have z : (n:ℝ)*(q-r)*(1-q-r)=0 := by linear_combination var
    have a := (mul_eq_zero.mp ((mul_eq_zero.mp z).resolve_right (by linarith))).resolve_left
      (Nat.cast_ne_zero.mpr nonempty.ne')
    have eq := sub_eq_zero.mp a; subst r; refine ⟨rfl,?_⟩; intro i bound
    induction i with
    | zero => exact left.1.trans left.2.symm
    | succ i ih => have h := ms i (by omega); dsimp [mean] at h; rw [ih (by omega)] at h
                   have f : (1-2*q)*(s (i+1)-t (i+1))=0 := by linear_combination h
                   exact sub_eq_zero.mp ((mul_eq_zero.mp f).resolve_left (by linarith))
  · rintro ⟨rfl,h⟩; refine ⟨rfl,?_⟩; intro i hi; simp [mean,h i hi.le,h _ hi]
  · let u := fun i : ℕ ↦ if i=1 then (1/4:ℝ) else 0
    refine ⟨u,fun _ ↦ 0,by simp [u],rfl,by simp [u],rfl,by norm_num [u],?_⟩
    intro i h; interval_cases i <;> norm_num [mean,u]

/-- **Arbitrary dependence among swap decisions drops out of the alternating variance.**
Take any finite law on swap patterns and center each edge indicator by its marginal.
The centered edge deviations at the two missing boundary edges are zero. Conditional bit
errors are independent with a common crossover probability. In the resulting covariance
matrix the swap term is the expected product of adjacent edge-deviation sums, scaled by
the squared read gain. Its contribution to the alternating variance vanishes exactly.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, binary words and coordinate errors, pp. 132–134; §3.5.4, variance, pp. 68–69. Vadhan
expands the variance of a sample sum. The cancellation of correlated checkerboard swap errors is
proved here. -/
theorem cancellation {J : Type*} [Fintype J] (w : J → ℝ) (e : J → ℕ → ℝ) (n : ℕ) (q : ℝ)
    (bounds : ∀ j, e j 0 = 0 ∧ e j n = 0) :
    let s := fun i : ℕ ↦ (-1:ℝ)^i
    let v := fun j i ↦ s i*(e j i+e j (i+1))
    (∑ i ∈ range n,∑ k ∈ range n,((1-2*q)^2*(∑ j,w j*v j i*v j k)+
      (if i=k then q*(1-q) else 0)))=n*q*(1-q) := by
  intro s v
  have zero j : (∑ i ∈ range n,v j i)=0 := by
    have delta i : v j i=s i*e j i-s (i+1)*e j (i+1) := by dsimp [v,s]; rw [pow_succ]; ring
    simp_rw [delta]; rw [sum_range_sub',(bounds j).1,(bounds j).2,mul_zero,mul_zero,sub_zero]
  have cross i : (∑ k ∈ range n,∑ j,w j*v j i*v j k)=0 := by
    rw [sum_comm]; simp_rw [← mul_sum,zero,mul_zero,sum_const_zero]
  simp only [sum_add_distrib,← mul_sum,cross,mul_zero,zero_add,sum_ite_eq]
  rw [sum_congr rfl (fun i hi ↦ ite_eq_left hi),sum_const,card_range,nsmul_eq_mul]; ring

end MathlibExt.InformationTheory.CheckerboardSwapReadNoise
