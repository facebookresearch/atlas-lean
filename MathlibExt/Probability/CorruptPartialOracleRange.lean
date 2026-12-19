/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Certified score range from corrupt partial reads

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23 and Algorithm 2.24, p. 24. Vadhan asks to approximate a bounded
oracle average. The partial-report corruption model, extremal totals and minimax radius are proved
here.
-/

@[expose] public section
namespace MathlibExt.Probability.CorruptPartialOracleRange
open Finset
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- **Admissible bounded-oracle completion.** Values lie in the unit interval.
Among the read positions, at most $b$ true values differ from their reports. Unread
positions are unconstrained apart from their range.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23 and Algorithm 2.24, p. 24. Vadhan estimates a bounded oracle
average. This completion model allows both omitted and corrupt observations. -/
def fits (S : Finset I) (y : I → ℝ) (b : ℕ) (x : I → ℝ) :=
  (∀ i,x i ∈ Set.Icc (0:ℝ) 1) ∧ (S.filter (fun i ↦ x i≠y i)).card≤b

/-- **Sharp bounds and minimax center for a partially reported total.** With
nonnegative weights, the lower endpoint subtracts the largest admissible loss of reported
mass from the observed total. The upper endpoint adds all unread weight and the largest
admissible upward correction. Both endpoints are realized, potentially on different bad
sets. Their midpoint minimizes worst absolute error, and half their difference is the
exact required radius. The weights need not be normalized; normalized weights give a mean.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23 and Algorithm 2.24, p. 24. Vadhan asks for a bounded
finite-oracle average. The corrupt partial-transcript bounds and minimax error certificate are
proved here. -/
theorem rangeFit (S : Finset I) (b : ℕ) (w y : I → ℝ) (nn : ∀ i, 0 ≤ w i)
    (hy : ∀ i ∈ S, y i ∈ Set.Icc (0 : ℝ) 1) :
    let M := S.powerset.filter (fun T ↦ T.card≤b)
    let obs := ∑ i ∈ S,w i*y i; let U := ∑ i ∈ Sᶜ,w i
    let loss := fun T : Finset I ↦ ∑ i ∈ T,w i*y i
    let gain := fun T : Finset I ↦ ∑ i ∈ T,w i*(1-y i)
    let total := fun x : I → ℝ ↦ ∑ i,w i*x i
    ∃ L ∈ M,∃ H ∈ M,(∀ T ∈ M,loss T≤loss L ∧ gain T≤gain H) ∧
      let lo := obs-loss L; let hi := obs+U+gain H
      (∃ x,fits S y b x ∧ total x=lo) ∧ (∃ x,fits S y b x ∧ total x=hi) ∧
      ∀ c d : ℝ,(∀ x,fits S y b x → |total x-c|≤d) ↔ |c-(hi+lo)/2|+(hi-lo)/2≤d := by
  classical
  intro M obs U loss gain total
  have mem T : T ∈ M ↔ T ⊆ S ∧ T.card≤b := by simp [M]
  have ne : M.Nonempty := ⟨∅,(mem ∅).mpr (by simp)⟩
  obtain ⟨L,l,maxl⟩ := exists_max_image M loss ne
  obtain ⟨H,h,maxh⟩ := exists_max_image M gain ne
  let low := fun (T : Finset I) i ↦ if i ∈ S \ T then y i else 0
  let high := fun (T : Finset I) i ↦ if i ∈ S \ T then y i else 1
  have forms T (sub : T ⊆ S) : total (low T)=obs-loss T ∧ total (high T)=obs+U+gain T := by
    have e := sum_sdiff (f := fun i ↦ w i*y i) sub
    have u := sum_add_sum_compl S w
    have wt := sum_sdiff (f := w) sub
    have outside := sum_add_sum_compl (S \ T) w
    have com : gain T=(∑ i ∈ T,w i)-loss T := by
      dsimp [gain,loss]; simp_rw [mul_sub,mul_one,sum_sub_distrib]
    have f (k : ℝ) : (∑ i,w i*(if i ∈ S \ T then y i else k))=
        (∑ i ∈ S \ T,w i*y i)+(∑ i ∈ (S \ T)ᶜ,w i)*k := by
      rw [sum_mul]; simp_rw [mul_ite]; rw [sum_ite]
      have inside : univ.filter (fun i ↦ i ∈ S \ T)=S \ T := by ext; simp
      have outside : univ.filter (fun i ↦ i ∉ S \ T)=(S \ T)ᶜ := by ext; simp
      rw [inside,outside]
    dsimp only [total,low,high]; rw [f,f,com]; dsimp only [obs,loss,U]; constructor <;> linarith
  have possible T (ht : T ∈ M) k (hk : k ∈ Set.Icc (0:ℝ) 1) :
      fits S y b (fun i ↦ if i ∈ S \ T then y i else k) := by
    refine ⟨fun i ↦ by
      change (if i ∈ S \ T then y i else k) ∈ _
      split_ifs with hit; exacts [hy i (mem_sdiff.mp hit).1,hk],?_⟩
    apply le_trans (card_le_card (t := T) ?_) ((mem T).mp ht).2
    intro i hi; have m := mem_filter.mp hi; by_contra bad
    exact m.2 (ite_eq_left (mem_sdiff.mpr ⟨m.1,bad⟩))
  refine ⟨L,l,H,h,fun T t ↦ ⟨maxl T t,maxh T t⟩,?_⟩
  intro lo hi
  have xl := possible L l 0 (by constructor <;> norm_num)
  have xh := possible H h 1 (by constructor <;> norm_num)
  have el := (forms L ((mem _).mp l).1).1; have eh := (forms H ((mem _).mp h).1).2
  refine ⟨⟨low L,xl,el⟩,⟨high H,xh,eh⟩,?_⟩; intro c d
  have bounds x (hx : fits S y b x) : lo≤total x ∧ total x≤hi := by
    let T := S.filter (fun i ↦ x i≠y i); have sub : T ⊆ S := filter_subset ..
    have mt := (mem _).mpr ⟨sub,hx.2⟩
    have pt i : low T i≤x i ∧ x i≤high T i := by
      by_cases m : i ∈ S \ T
      · have e : x i=y i := by
          by_contra bad; exact (mem_sdiff.mp m).2 (mem_filter.mpr ⟨(mem_sdiff.mp m).1,bad⟩)
        simp only [low,high,ite_eq_left m,e,le_refl,and_self]
      · simpa only [low,high,ite_eq_right m] using (show 0≤x i ∧ x i≤1 from hx.1 i)
    have bl := sum_le_sum (s := univ) (fun i _ ↦ mul_le_mul_of_nonneg_left (pt i).1 (nn i))
    have bh := sum_le_sum (s := univ) (fun i _ ↦ mul_le_mul_of_nonneg_left (pt i).2 (nn i))
    change total (low T)≤total x at bl; change total x≤total (high T) at bh
    rw [(forms T sub).1] at bl; rw [(forms T sub).2] at bh; dsimp [lo,hi]
    constructor <;> linarith [maxl T mt,maxh T mt]
  constructor
  · intro all; have a := all _ xl; have z := all _ xh
    change |total (low L)-c|≤d at a; change |total (high H)-c|≤d at z
    change total (low L)=lo at el; change total (high H)=hi at eh
    rw [el,abs_le] at a; rw [eh,abs_le] at z; by_cases sign : 0≤c-(hi+lo)/2
    · rw [abs_of_nonneg sign]; linarith
    · rw [abs_of_neg (lt_of_not_ge sign)]; linarith
  · intro good x hx; have bds := bounds x hx; rw [abs_le]; constructor <;>
      linarith [le_abs_self (c-(hi+lo)/2),neg_le_abs (c-(hi+lo)/2)]

end MathlibExt.Probability.CorruptPartialOracleRange
