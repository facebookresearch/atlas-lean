/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# Fixed-cardinality tests with one forced decision

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, statistical distance as an event test, p. 169. Vadhan takes a maximum over events. The
fixed-size inclusion and exclusion sensitivities and signed reconstruction are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.PinnedCardinalityTestContrasts
open Finset
variable {I : Type*} [DecidableEq I]

/-- **One-label decision contrast for a fixed-size event test.** Relative to a top set
$S$, let $a$ have its least selected score and $b$ the largest omitted score. Compare the best
score forced to include the tested label to the best score forced to omit it.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, statistical distance as an event test, p. 169. Vadhan optimizes over event tests. This
fixed-size one-label sensitivity is defined here. -/
noncomputable def contrast (x : I → ℝ) (S : Finset I) (a b i : I) :=
  if i∈S then x i-x b else x i-x a

private theorem upper (x : I → ℝ) (S T : Finset I) (size : T.card = S.card) (z : ℝ)
    (out : ∀ i ∈ T \ S, x i ≤ z) (inside : ∀ i ∈ S \ T, z ≤ x i) :
    (∑ i ∈ T,x i) ≤ ∑ i ∈ S,x i := by
  have a := sum_le_sum out; have b := sum_le_sum inside
  simp only [sum_const,nsmul_eq_mul,card_sdiff_comm size] at a
  simp only [sum_const,nsmul_eq_mul] at b
  have t := sum_sdiff (f := x) (inter_subset_left : T∩S⊆T)
  have s := sum_sdiff (f := x) (inter_subset_right : T∩S⊆S)
  have et : T\(T∩S)=T\S := by ext; simp
  have es : S\(T∩S)=S\T := by ext; simp
  rw [et] at t; rw [es] at s; linarith only [a,b,t,s]

/-- **All label-pin contrasts determine the signed zero-sum score, even across ties.**
Use a finite alphabet and a nonempty proper top set. Let $a$ be a lowest selected label and
$b$ a highest omitted label. Assume every selected score is at least every omitted score.
Among sets of the same size the stated contrast is precisely the difference of the inclusion-
and exclusion-constrained optima. Its smallest absolute value gives the boundary gap. Subtract
that gap from positive contrasts and center the result to reconstruct every discrepancy.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, statistical distance as an event test, p. 169. Vadhan describes distinguishing events by
signed mass differences. The two pinned optima and the inverse from their contrasts are proved
here. -/
theorem recover [Fintype I] (x : I → ℝ) (zero : (∑ i, x i) = 0) (S : Finset I) (a b : I)
    (ha : a ∈ S) (hb : b ∉ S) (low : ∀ i ∈ S, x a ≤ x i) (high : ∀ i ∉ S, x i ≤ x b)
    (sep : x b ≤ x a) :
    let D := contrast x S a b; let g := x a-x b
    let q := fun i ↦ D i-(if 0 < D i then g else 0)
    let scores := fun (i : I) (t : Prop) ↦
      {v : ℝ | ∃ T : Finset I,T.card=S.card ∧ (i∈T ↔ t) ∧ v=∑ j ∈ T,x j}
    (∀ i,∃ u v,IsGreatest (scores i True) u ∧ IsGreatest (scores i False) v ∧ D i=u-v) ∧
      IsLeast (Set.range (fun i ↦ |D i|)) g ∧ ∀ i,x i=q i-(∑ j,q j)/Fintype.card I := by
  classical
  intro D g q scores
  have top T (sz : T.card=S.card) : (∑ i ∈ T,x i) ≤ ∑ i ∈ S,x i := by
    apply upper x S T sz (x a)
    · intro i hi; exact (high i (mem_sdiff.mp hi).2).trans sep
    · intro i hi; exact low i (mem_sdiff.mp hi).1
  have swap (u v : I) (hu : u∈S) (hv : v∉S) :
      let R := insert v (S.erase u)
      R.card=S.card ∧ (∑ i ∈ R,x i)=(∑ i ∈ S,x i)-x u+x v := by
    intro R; have vv : v∉S.erase u := fun h ↦ hv (mem_of_mem_erase h)
    dsimp only [R]; rw [card_insert_of_notMem vv,card_erase_of_mem hu,sum_insert vv]
    have eq := sum_erase_add S x hu; have := card_pos.mpr ⟨u,hu⟩; exact ⟨by omega,by linarith⟩
  refine ⟨?_,⟨?_,?_⟩,?_⟩
  · intro i; by_cases hi : i∈S
    · let R := insert b (S.erase i); obtain ⟨sz,val⟩ := swap i b hi hb
      have no : i∉R := by simp [R,show i≠b from fun e ↦ hb (e ▸ hi)]
      refine ⟨_,_,⟨⟨S,rfl,by simp [hi],rfl⟩,?_⟩,⟨⟨R,sz,by simp [no],rfl⟩,?_⟩,?_⟩
      · rintro _ ⟨T,k,_,rfl⟩; exact top T k
      · rintro _ ⟨T,k,pin,rfl⟩; apply upper x R T (k.trans sz.symm) (x b)
        · intro j m; obtain ⟨jt,jr⟩ := mem_sdiff.mp m; apply high j; intro js
          by_cases eq : j=i
          · exact pin.mp (eq ▸ jt)
          · exact jr (mem_insert_of_mem (mem_erase.mpr ⟨eq,js⟩))
        · intro j m; rcases mem_insert.mp (mem_sdiff.mp m).1 with rfl|js
          · exact le_rfl
          · exact sep.trans (low _ (mem_of_mem_erase js))
      · dsimp [D,contrast]; rw [ite_eq_left hi,val]; ring
    · let R := insert i (S.erase a); obtain ⟨sz,val⟩ := swap a i ha hi
      refine ⟨_,_,⟨⟨R,sz,by simp [R],rfl⟩,?_⟩,⟨⟨S,rfl,by simp [hi],rfl⟩,?_⟩,?_⟩
      · rintro _ ⟨T,k,pin,rfl⟩; apply upper x R T (k.trans sz.symm) (x a)
        · intro j m; obtain ⟨_,jr⟩ := mem_sdiff.mp m; by_cases js : j∈S
          · by_cases eq : j=a
            · simp [eq]
            · exact (jr (mem_insert_of_mem (mem_erase.mpr ⟨eq,js⟩))).elim
          · exact (high j js).trans sep
        · intro j m; obtain ⟨jr,jt⟩ := mem_sdiff.mp m; rcases mem_insert.mp jr with rfl|js
          · exact (jt (pin.mpr trivial)).elim
          · exact low _ (mem_of_mem_erase js)
      · rintro _ ⟨T,k,_,rfl⟩; exact top T k
      · dsimp [D,contrast]; rw [ite_eq_right hi,val]; ring
  · exact ⟨a,by simp [D,contrast,ha,g,abs_of_nonneg (sub_nonneg.mpr sep)]⟩
  · rintro _ ⟨i,rfl⟩; by_cases h : i∈S
    · simp only [D,contrast,ite_eq_left h,g]
      rw [abs_of_nonneg (sub_nonneg.mpr (sep.trans (low i h)))]; linarith [low i h]
    · simp only [D,contrast,ite_eq_right h,g]
      rw [abs_of_nonpos (sub_nonpos.mpr ((high i h).trans sep))]; linarith [high i h]
  · have qx i : q i=x i-x a := by
      by_cases inside : i∈S
      · simp only [q,D,contrast,g,ite_eq_left inside]; split_ifs <;> linarith [low i inside]
      · simp only [q,D,contrast,g,ite_eq_right inside]; split_ifs <;> linarith [high i inside]
    have card : (Fintype.card I : ℝ)≠0 := by
      let _ : Nonempty I := ⟨a⟩; exact_mod_cast Fintype.card_ne_zero
    intro i; simp_rw [qx,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,zero]
    field_simp [card]; ring

end MathlibExt.Probability.PinnedCardinalityTestContrasts
