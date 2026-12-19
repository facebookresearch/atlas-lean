/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Source identification from pairwise winner observations

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1–6.1.2, finite sources and atom masses, pp. 169, 172–173; §6.2.1, independent copies, p.
180. Vadhan describes finite source laws and compares independent copies. The winner observation,
inverse identity and stability estimate are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.PairedSelectorSourceInverse
open Finset
variable {I : Type*} [Fintype I]

/-- **Conditional winner multiplier.** Given a skew comparison advantage $A$ with
entries between minus and plus one, the chance of choosing the first of two labels is
$(1+A_{ij})/2$. Under iid sampling the winner mass at $i$ equals its original mass times
this multiplier, even when preferences cycle.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1–6.1.2, finite sources and atom masses, pp. 169, 172–173; §6.2.1, independent copies, p.
180. Vadhan compares independent draws from finite laws. The randomized pair selector and this
multiplier are defined here. -/
noncomputable def factor (A : I → I → ℝ) (p : I → ℝ) (i : I) := 1+∑ j,A i j*p j

/-- **Winner observations determine the input law.** Draw twice independently from
an unknown finite law, using one fixed randomized pair-comparison rule with opposite signed
advantages on reversal and magnitude at most one. Equality of winner distributions implies
equality of input laws, including atoms of zero mass. For two everywhere positive laws the
weighted squared input discrepancy is bounded by the squared output discrepancy with the
reciprocal multiplier weights. The displayed identity also keeps the signed cross term.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1–6.1.2, finite sources and atom masses, pp. 169, 172–173; §6.2.1, independent copies, p.
180. Vadhan discusses finite sources and independent copies. This inverse and its weighted error
estimate for winner-only reports are proved here. -/
theorem identify (A : I → I → ℝ) (skew : ∀ i j, A i j = -A j i) (lo : ∀ i j, -1 ≤ A i j)
    (p q : I → ℝ) (pn : ∀ i, 0 ≤ p i) (qn : ∀ i, 0 ≤ q i)
    (po : (∑ i, p i) = 1) (qo : (∑ i, q i) = 1) :
    let F := factor A; let W := fun r i ↦ r i*F r i; let d := fun i ↦ p i-q i
    let e := fun i ↦ W p i-W q i
    (W p=W q ↔ p=q) ∧ ((∀ i,0<p i) → (∀ i,0<q i) →
      (∑ i,e i*d i/q i)=(∑ i,F p i*(d i)^2/q i) ∧
      (∑ i,F p i*(d i)^2/q i)≤∑ i,(e i)^2/(q i*F p i)) := by
  classical
  intro F W d e
  have bound (r : I → ℝ) (nn : ∀ i,0≤r i) (unit : (∑ i,r i)=1) i : r i≤F r i := by
    have diag : A i i=0 := by linarith only [skew i i]
    have l := sum_le_sum (s := univ.erase i) (fun j _ ↦ mul_le_mul_of_nonneg_right (lo i j) (nn j))
    simp only [neg_one_mul,sum_neg_distrib] at l
    have x := sum_erase_add univ r (mem_univ i)
    have y := sum_erase_add univ (fun j ↦ A i j*r j) (mem_univ i)
    rw [diag,zero_mul,add_zero] at y; dsimp [F,factor]; linarith only [l,x,y,unit]
  let H := fun i ↦ ∑ j,A i j*d j
  have diff i : F p i-F q i=H i := by
    dsimp [F,factor,H,d]; rw [add_sub_add_left_eq_sub,← sum_sub_distrib]; simp_rw [mul_sub]
  have cancel : (∑ i,d i*H i)=0 := by
    dsimp [H]; simp_rw [mul_sum]
    have sw := sum_comm (s := (univ : Finset I)) (t := univ) (f := fun i j ↦ d i*(A i j*d j))
    have neg (i j : I) : d i*(A i j*d j)= -(d j*(A j i*d i)) := by rw [skew i j]; ring
    have z : (∑ j,∑ i,d i*(A i j*d j))= -(∑ i,∑ j,d i*(A i j*d j)) := by
      rw [← sum_neg_distrib]; apply sum_congr rfl; intro j _; rw [← sum_neg_distrib]
      exact sum_congr rfl (fun i _ ↦ neg i j)
    linarith only [sw,z]
  have delta i : e i=F p i*d i+q i*H i := by dsimp [e,W,d]; rw [← diff]; ring
  have id (support : ∀ i,q i=0 → d i=0) : (∑ i,e i*d i/q i)=∑ i,F p i*(d i)^2/q i := by
    have step i : e i*d i/q i=F p i*(d i)^2/q i+d i*H i := by
      by_cases z : q i=0
      · simp [support i z]
      · rw [delta]; field_simp [z]
    simp_rw [step,sum_add_distrib,cancel,add_zero]
  constructor
  · constructor; swap; · rintro rfl; rfl
    intro same
    have zeros i : p i=0 ↔ q i=0 := by
      have e := congrFun same i; change p i*F p i=q i*F q i at e
      constructor
      · intro z; rw [z,zero_mul] at e; by_contra n; have pos := lt_of_le_of_ne (qn i) (Ne.symm n)
        linarith only [mul_pos pos (pos.trans_le (bound q qn qo i)),e]
      · intro z; rw [z,zero_mul] at e; by_contra n; have pos := lt_of_le_of_ne (pn i) (Ne.symm n)
        linarith only [mul_pos pos (pos.trans_le (bound p pn po i)),e]
    have support i (z : q i=0) : d i=0 := by dsimp [d]; rw [(zeros i).mpr z,z,sub_self]
    have h := id support; have e0 i : e i=0 := sub_eq_zero.mpr (congrFun same i)
    simp only [e0,zero_mul,zero_div,sum_const_zero] at h
    funext i; by_cases n : q i=0; · rw [(zeros i).mpr n,n]
    have pi := lt_of_le_of_ne (pn i) (Ne.symm (fun z ↦ n ((zeros i).mp z)))
    have qi := lt_of_le_of_ne (qn i) (Ne.symm n)
    have pos := pi.trans_le (bound p pn po i)
    have each := (sum_eq_zero_iff_of_nonneg (s := univ) (fun j _ ↦ div_nonneg
      (mul_nonneg ((pn j).trans (bound p pn po j)) (sq_nonneg (d j))) (qn j))).mp h.symm
      i (mem_univ _)
    by_contra ne
    linarith only [each,div_pos (mul_pos pos (sq_pos_of_ne_zero (sub_ne_zero.mpr ne))) qi]
  · intro pp qq; have h := id (fun i z ↦ ((qq i).ne' z).elim)
    refine ⟨h,?_⟩; have sq i : 0≤(e i)^2/(q i*F p i)-2*(e i*d i/q i)+F p i*(d i)^2/q i := by
      have fp := (pp i).trans_le (bound p pn po i)
      have l := div_nonneg (sq_nonneg (e i-F p i*d i)) (mul_pos (qq i) fp).le
      convert l using 1; field_simp [(qq i).ne',fp.ne']; ring
    have s := sum_nonneg (s := univ) (fun i _ ↦ sq i)
    simp_rw [sum_add_distrib,sum_sub_distrib,← mul_sum] at s
    linarith only [s,h]

end MathlibExt.Probability.PairedSelectorSourceInverse
