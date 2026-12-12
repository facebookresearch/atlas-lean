/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Pi
public import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity
open Finset Function

/-- **A pseudo-junta can change only at a coordinate revealed on one side of resampling.**
A local test declares its finite coordinate set visible when it accepts. A decoder sees
the values on the union of the declared sets and a blank symbol elsewhere. Under a
finite product law, summing the probabilities of an output change after refreshing one
coordinate costs at most twice the expected visible size. For sign outputs twice that
sum is total influence, giving the factor four. Marginals may differ by coordinate.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 10.39, p. 322, which asks for the total-influence bound for
sign-valued pseudo-juntas under a common product law. The resampling charge for arbitrary output
labels and coordinate-dependent finite marginals is proved here; for sign outputs total
influence is twice the summed disagreement probability. -/
theorem pseudo_junta_resampling_charge {I X J Y : Type*} [Fintype I] [DecidableEq I]
    [Fintype X] [Fintype J] [DecidableEq Y] (dom : J → Finset I) (test : J → (I → X) → Bool)
    (locality : ∀ j x y, (∀ i ∈ dom j, x i = y i) → test j x = test j y)
    (decode : (I → Option X) → Y) (p : I → X → ℝ) (pos : ∀ i a, 0 ≤ p i a)
    (mass : ∀ i, ∑ a, p i a = 1) :
    let vis := fun x => (univ.filter (fun j => test j x)).biUnion dom
    let f := fun x => decode (fun i => if i∈vis x then some (x i) else none)
    let P := fun x => ∏ i,p i (x i)
    let δ := ∑ i,∑ x,∑ a,P x*p i a*(if f x≠f (update x i a) then 1 else 0)
    let width := ∑ x,P x*(vis x).card
    δ≤2*width ∧ 2*δ≤4*width := by
  classical
  intro vis f P δ width
  have flag (j : J) (x : I → X) (i : I) (a : X) (no : i∉vis x) (no' : i∉vis (update x i a)) :
      test j x=test j (update x i a) := by
    by_cases hi : i∈dom j
    · have l : test j x=false := by
        cases h : test j x <;> simp_all [vis,mem_biUnion,mem_filter]
      have r : test j (update x i a)=false := by
        by_contra h; apply no'; exact mem_biUnion.mpr ⟨j,by simp [h],hi⟩
      rw [l,r]
    · apply locality; intro z hz; rw [update_of_ne (by rintro rfl; exact hi hz)]
  let v (i : I) (x : I → X) : ℝ := if i∈vis x then 1 else 0
  have charge i x a : (if f x≠f (update x i a) then 1 else 0 : ℝ)≤v i x+v i (update x i a) := by
    by_cases h : i∈vis x <;> by_cases e : i∈vis (update x i a)
    all_goals try { dsimp only [v]; simp only [h,e,ite_true,ite_false]; split_ifs <;> norm_num }
    have eq : vis x=vis (update x i a) := by dsimp [vis]; simp_rw [← flag _ x i a h e]
    have out : f x=f (update x i a) := by
      apply congrArg decode; funext z; rw [← eq]; split_ifs with hz
      · rw [update_of_ne (by rintro rfl; exact h hz)]
      · rfl
    simp [out,v,h,e]
  have wpos (x : I → X) : 0≤P x := Finset.prod_nonneg fun i _ => pos i _
  let swap (i : I) : ((I → X) × X) ≃ ((I → X) × X) :=
    Function.Involutive.toPerm (fun z => (update z.1 i z.2,z.1 i))
      (by intro z; ext <;> simp [update_idem])
  have inv (i : I) (x : I → X) (a : X) : P (update x i a)*p i (x i)=P x*p i a := by
    dsimp only [P]; rw [← prod_erase_mul _ _ (mem_univ i),
      ← prod_erase_mul univ (fun j => p j (x j)) (mem_univ i)]
    simp only [update_self]; rw [mul_right_comm]; congr 2
    apply prod_congr rfl; intro j hj; rw [update_of_ne (mem_erase.mp hj).1]
  have eq (i : I) : (∑ x,∑ a,P x*p i a*v i (update x i a))=∑ x,P x*v i x := by
    let F (z : (I → X) × X) := P z.1*p i z.2*v i z.1
    have e := (swap i).sum_comp F
    simp only [Fintype.sum_prod_type] at e
    change (∑ x,∑ a,P (update x i a)*p i (x i)*v i (update x i a))=_ at e
    simp_rw [inv] at e; rw [e]; dsimp [F]
    simp_rw [mul_right_comm (P _) (p i _),← mul_sum,mass,mul_one]
  have first (i : I) : (∑ x,∑ a,P x*p i a*v i x)=∑ x,P x*v i x := by
    simp_rw [mul_right_comm (P _) (p i _),← mul_sum,mass,mul_one]
  have total : δ≤2*width := by
    calc
      δ ≤ ∑ i,∑ x,∑ a,P x*p i a*(v i x+v i (update x i a)) := by
        unfold δ; gcongr with i _ x _ a _
        · exact mul_nonneg (wpos x) (pos i a)
        · exact charge i x a
      _ = ∑ i,((∑ x,P x*v i x)+(∑ x,P x*v i x)) := by simp_rw [mul_add,sum_add_distrib,first,eq]
      _ = 2*width := by
        rw [sum_add_distrib,Finset.sum_comm]; simp_rw [← mul_sum]; dsimp [width,v]; simp [← two_mul]
  exact ⟨total,by linarith⟩

end MathlibExt.Complexity
