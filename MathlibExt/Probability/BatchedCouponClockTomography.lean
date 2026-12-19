/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Completion means determine random batch arrivals

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, iid finite samples, p. 24; §2.4.2, hitting times, pp. 35–36. Vadhan uses iid samples and
considers hitting times of a walk. The joint batch arrival model and inverse from target-wise mean
times are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.BatchedCouponClockTomography
open Finset
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- **Signed menu contrast of completion times.** On a nonempty menu sum over all
its submenus with sign positive for odd size and negative for even size. The mean time of
the empty menu is taken to be zero.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, iid finite samples, p. 24; §2.4.2, hitting times, pp. 35–36. Vadhan studies finite
sampling and hitting times. This menu-wise contrast is defined here. -/
noncomputable def contrast (T : Finset I → ℝ) (S : Finset I) :=
  -(∑ U ∈ S.powerset,(-1 : ℝ)^U.card*T U)

omit [Fintype I] in
private theorem vanish (T : Finset I → ℝ) (S A : Finset I) :
    contrast (fun U ↦ T (U \ A)) S=if Disjoint S A then contrast T S else 0 := by
  classical
  by_cases dis : Disjoint S A
  · rw [ite_eq_left dis]; dsimp [contrast]; congr 1; apply sum_congr rfl; intro U h
    have sub := mem_powerset.mp h; rw [Finset.sdiff_eq_self_iff_disjoint.mpr (dis.mono_left sub)]
  · rw [ite_eq_right dis]; obtain ⟨i,ins,ina⟩ := not_disjoint_iff.mp dis
    let V := S.erase i; have back : insert i V=S := insert_erase ins
    dsimp [contrast]; rw [← back,sum_powerset_insert (notMem_erase i S)]
    have inv (U : Finset I) (hu : U∈V.powerset) :
        (-1:ℝ)^(insert i U).card*T (insert i U \ A)= -((-1:ℝ)^U.card*T (U \ A)) := by
      have ni : i∉U := fun hi ↦ notMem_erase i S ((mem_powerset.mp hu) hi)
      have cut : insert i U \ A=U \ A := by ext j; by_cases e : j=i <;> simp_all
      rw [card_insert_of_notMem ni,pow_succ,cut]; ring
    have z := sum_congr rfl inv; rw [z,sum_neg_distrib]; ring

/-- **All target-mean clocks identify the full batch law.** On a finite label set,
independent rounds supply random subsets, possibly empty. Suppose finite mean completion
times are zero for the empty target and satisfy the one-step waiting equation for each
nonempty target. Its signed submenu contrast multiplied by its one-round hit probability
is one. Thus any two normalized batch laws satisfying the equations for the same mean table
coincide on every subset. The algebra permits signed coefficients; in the probabilistic
interpretation these coefficients are nonnegative and every singleton must be hittable.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, iid finite samples, p. 24; §2.4.2, hitting times, pp. 35–36. Vadhan studies iid finite
samples and random-walk hitting times. The batched acquisition experiment and recovery of its
full arrival law from menu-wise means are proved here. -/
theorem identify (T : Finset I → ℝ) (empty : T ∅ = 0) :
    let fits := fun p : Finset I → ℝ ↦ (∑ A,p A)=1 ∧ ∀ S : Finset I,S.Nonempty →
      T S=1+∑ A,p A*T (S \ A)
    let miss := fun (p : Finset I → ℝ) S ↦ ∑ A,if Disjoint S A then p A else 0
    (∀ p,fits p → ∀ S,S.Nonempty → contrast T S*(1-miss p S)=1) ∧ ∀ p q,fits p → fits q → p=q := by
  classical
  intro fits miss
  have calcHit (p : Finset I → ℝ) (fp : fits p) (S : Finset I) (ne : S.Nonempty) :
      contrast T S*(1-miss p S)=1 := by
    let g := fun U : Finset I ↦ ∑ A,p A*T (U \ A)
    have eq U : T U=(if U=∅ then 0 else 1)+g U := by
      by_cases z : U=∅; · simp [z,g,empty]
      simpa [z,g] using fp.2 U (nonempty_iff_ne_empty.mpr z)
    have signed : (∑ U ∈ S.powerset,(-1:ℝ)^U.card) = 0 := by
      exact_mod_cast (show (∑ U ∈ S.powerset,(-1:ℤ)^U.card)=0 by
        rw [sum_powerset_neg_one_pow_card,ite_eq_right ne.ne_empty])
    have ones : (∑ U ∈ S.powerset,(-1:ℝ)^U.card*(if U=∅ then 0 else 1)) = -1 := by
      have cell (U : Finset I) : (-1:ℝ)^U.card*(if U=∅ then 0 else 1)=
          (-1:ℝ)^U.card-(if U=∅ then 1 else 0) := by
        by_cases z : U=∅ <;> simp [z]
      simp_rw [cell,sum_sub_distrib,signed]; simp
    have mix : contrast g S=miss p S*contrast T S := by
      dsimp [contrast,g]; simp_rw [mul_sum]; rw [sum_comm,← sum_neg_distrib]
      dsimp only [miss]; rw [sum_mul]
      apply sum_congr rfl; intro A _
      calc -(∑ U ∈ S.powerset,(-1:ℝ)^U.card*(p A*T (U \ A)))=
          p A*contrast (fun U ↦ T (U \ A)) S := by
            dsimp [contrast]; rw [mul_neg,mul_sum]; congr 1; apply sum_congr rfl; intros; ring
           _ = _ := by rw [vanish]; by_cases dis : Disjoint S A
                       · simp only [ite_eq_left dis,contrast]
                       · simp only [ite_eq_right dis,mul_zero,zero_mul]
    have book : contrast T S=1+contrast g S := by
      have cell (U : Finset I) : (-1:ℝ)^U.card*T U=
          (-1:ℝ)^U.card*(if U=∅ then 0 else 1)+(-1:ℝ)^U.card*g U := by rw [eq U,mul_add]
      have e := sum_congr (s₁ := S.powerset) rfl (fun U _ ↦ cell U)
      rw [sum_add_distrib,ones] at e; dsimp only [contrast]; linarith only [e]
    rw [mix] at book; linarith only [book]
  refine ⟨calcHit,?_⟩; intro p q fp fq
  have equal S : miss p S=miss q S := by
    by_cases ne : S.Nonempty
    · have a := calcHit p fp S ne; have b := calcHit q fq S ne
      have nz : contrast T S≠0 := by intro z; rw [z,zero_mul] at a; norm_num at a
      have e := mul_left_cancel₀ nz (a.trans b.symm); linarith only [e]
    · rw [not_nonempty_iff_eq_empty.mp ne]; simp [miss,fp.1,fq.1]
  funext S; induction S using Finset.strongInduction with
  | H S ih =>
    have measure := equal Sᶜ
    have sumE (w : Finset I → ℝ) : miss w Sᶜ=∑ A ∈ S.powerset,w A := by
      dsimp [miss]; rw [← sum_filter]; congr 1; ext A
      simp only [mem_filter,mem_univ,true_and,mem_powerset,Finset.disjoint_left]
      constructor
      · intro dis i hi; by_contra ne; exact dis (mem_compl.mpr ne) hi
      · intro sub i out hi; exact (mem_compl.mp out) (sub hi)
    rw [sumE,sumE] at measure
    have rest := sum_congr (s₁ := S.powerset.erase S) rfl (fun A ha ↦ ih A
      (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp (mem_erase.mp ha).2,(mem_erase.mp ha).1⟩))
    have h := sum_erase_add S.powerset p (mem_powerset_self S)
    have k := sum_erase_add S.powerset q (mem_powerset_self S)
    linarith only [rest,h,k,measure]

end MathlibExt.Probability.BatchedCouponClockTomography
