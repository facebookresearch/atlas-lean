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
# Variation frontier for thinning at a fixed rate

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definitions 6.1–6.2, pp. 168–169. Vadhan compares a deterministic output law with uniform.
Here randomized symbol-dependent rejection is permitted, the comparison law may be nonuniform, and
the acceptance budget is fixed.
-/

@[expose] public section
namespace MathlibExt.Probability.AcceptedMassVariationFrontier
open Finset
variable {I : Type*} [Fintype I]

/-- **Feasible retained masses.** Each output symbol can be accepted with its own
probability. Equivalently its retained mass lies between zero and its source mass, and
the retained masses have the required total. A zero source atom need never be accepted.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definitions 6.1–6.2, pp. 168–169. Vadhan defines finite source laws. This set describes
an additional randomized rejection step. -/
def feasible (p r : I → ℝ) (a : ℝ) := (∀ i,0 ≤ r i ∧ r i ≤ p i) ∧ (∑ i,r i)=a

/-- **Unavoidable target deficit.** At acceptance rate $a$, the requested amount of
symbol $i$ for exact target recovery is $a q_i$. Any part exceeding its available source
mass cannot be supplied by a rejection rule. Sum these positive deficits over all outputs.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definitions 6.1–6.2, pp. 168–169. The textbook measures statistical difference on a
finite alphabet. Here the comparison is made after conditioning on acceptance. -/
noncomputable def deficit (p q : I → ℝ) (a : ℝ) := ∑ i,max (a*q i-p i) 0

/-- **Sharp acceptance–variation frontier.** On a finite alphabet with normalized
nonnegative source and target and prescribed acceptance mass $0<a\le1$, the least possible
variation after acceptance is the total unavoidable deficit divided by $a$. One attaining
rule first keeps the available target overlap and fills the remaining budget proportionally
from excess source atoms. Exact target recovery at this rate is possible precisely when the
source covers the scaled target in every coordinate. For a uniform target this answers how
much thinning is needed to produce perfectly fair symbols.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definitions 6.1–6.2, pp. 168–169. Definition 6.2 gives the event discrepancy. The
fixed-acceptance optimization and explicit minimizing retained law are derived here. -/
theorem frontier (p q : I → ℝ) (a : ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (sp : ∑ i, p i = 1) (sq : ∑ i, q i = 1) (pos : 0 < a) (cap : a ≤ 1) :
    let tv := fun r : I → ℝ ↦ (∑ i,|r i/a-q i|)/2
    (∀ r,feasible p r a → deficit p q a/a ≤ tv r) ∧
      (∃ r,feasible p r a ∧ tv r=deficit p q a/a) ∧
      ((∃ r,feasible p r a ∧ ∀ i,r i/a=q i) ↔ ∀ i,a*q i ≤ p i) := by
  intro tv; let d := fun i ↦ a*q i
  have sd : ∑ i,d i=a := by dsimp [d]; rw [← mul_sum,sq,mul_one]
  have form (r : I → ℝ) (sr : (∑ i,r i)=a) : tv r=(∑ i,max (d i-r i) 0)/a := by
    have term i : |r i/a-q i|=(2*max (d i-r i) 0+(r i-d i))/a := by
      rw [show r i/a-q i=(r i-d i)/a by dsimp [d]; field_simp,abs_div,abs_of_pos pos]; congr 1
      rcases le_total (d i) (r i) with h|h
      · rw [max_eq_right (sub_nonpos.mpr h),abs_of_nonneg (sub_nonneg.mpr h)]; ring
      · rw [max_eq_left (sub_nonneg.mpr h),abs_of_nonpos (sub_nonpos.mpr h)]; ring
    dsimp [tv]; simp_rw [term,← sum_div,sum_add_distrib,sum_sub_distrib,← mul_sum,sr,sd]; ring
  have lower (r : I → ℝ) (h : feasible p r a) : deficit p q a/a ≤ tv r := by
    rw [form r h.2]; apply div_le_div_of_nonneg_right _ pos.le; apply sum_le_sum
    intro i _; exact max_le_max (sub_le_sub_left (h.1 i).2 _) le_rfl
  refine ⟨lower,?_,?_⟩
  · let m := fun i ↦ min (p i) (d i); let M := ∑ i,m i
    have sm : M ≤ a := sd ▸ sum_le_sum (fun i _ ↦ min_le_right (p i) (d i))
    let c := (a-M)/(1-M)
    have cn : 0 ≤ c := div_nonneg (sub_nonneg.mpr sm) (sub_nonneg.mpr (sm.trans cap))
    have cl : c ≤ 1 := by
      by_cases h : M=1
      · simp [c,h]
      · exact (div_le_one (sub_pos.mpr (lt_of_le_of_ne (sm.trans cap) h))).mpr (by linarith)
    let r := fun i ↦ m i+c*(p i-m i)
    have bounds i : 0 ≤ r i ∧ r i ≤ p i := by
      have m0 : 0 ≤ m i := le_min (hp i) (mul_nonneg pos.le (hq i))
      have m1 : m i ≤ p i := min_le_left ..
      dsimp [r]; constructor
      · exact add_nonneg m0 (mul_nonneg cn (sub_nonneg.mpr m1))
      · linarith [mul_le_mul_of_nonneg_right cl (sub_nonneg.mpr m1)]
    have sr : (∑ i,r i)=a := by
      dsimp [r]; rw [sum_add_distrib,← mul_sum,sum_sub_distrib,sp]; change M+c*(1-M)=a
      by_cases h : M=1
      · rw [h]; simp; linarith
      · dsimp [c]; field_simp [sub_ne_zero.mpr (Ne.symm h)]; ring
    refine ⟨r,⟨bounds,sr⟩,?_⟩; rw [form r sr]; congr 1; apply sum_congr rfl; intro i _
    rcases le_total (p i) (d i) with h|h
    · simp [r,m,min_eq_left h,d]
    · have more : d i ≤ r i := by
        dsimp [r,m]; rw [min_eq_right h]; linarith [mul_nonneg cn (sub_nonneg.mpr h)]
      rw [max_eq_right (sub_nonpos.mpr more),max_eq_right (sub_nonpos.mpr h)]
  · constructor
    · rintro ⟨r,feas,eq⟩ i; have e := (div_eq_iff pos.ne').mp (eq i); linarith [(feas.1 i).2]
    · intro ok
      exact ⟨d,⟨fun i ↦ ⟨mul_nonneg pos.le (hq i),ok i⟩,sd⟩,fun i ↦ by dsimp [d]; field_simp⟩

end MathlibExt.Probability.AcceptedMassVariationFrontier
