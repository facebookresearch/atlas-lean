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
# Pair moments from low-weight Hamming probes

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, coordinate words and Hamming distance, pp. 132–134; §3.5.4, pair moments, pp. 68–69. Vadhan
defines substitution distance and expands sampled second moments. The low-weight probe
reconstruction is proved here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.HammingProbePairMoments
open Finset
variable {I U : Type*} [DecidableEq I] [Fintype I] [Fintype U]

/-- **Distance to a binary mask.** Count disagreements with a reference word
which is one on the supplied mask and zero elsewhere. Use a real sum so that raw
moments of sampled distances need no integer coercions.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, coordinate words and Hamming distance, pp. 132–134; §3.5.4, pair moments, pp. 68–69. Vadhan
uses Hamming distance for finite words. Here the observations average powers of the distance from
prescribed reference masks. -/
noncomputable def dist (x : I → Bool) (S : Finset I) : ℝ :=
  ∑ i,if x i=decide (i ∈ S) then 0 else 1

/-- **Bit correlations from low-weight probes.** For a normalized finite law on
binary words, the mean distance change at a singleton gives the signed bit mean. A
mixed difference of four squared-distance means gives twice the signed pair product
mean at distinct sites. The diagonal pair moments are one. These small probes recover
the first two raw distance moments at every mask, with no independence assumption.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, coordinate words and Hamming distance, pp. 132–134; §3.5.4, pair moments, pp. 68–69. Vadhan
defines coordinate distance and expands second moments of sampled scores. The low-weight
reference probe identities and reconstruction formulas are proved here. -/
theorem recover (p : U → ℝ) (mass : (∑ u, p u) = 1) (x : U → I → Bool) :
    let E := fun f : U → ℝ ↦ ∑ u,p u*f u
    let z := fun u i ↦ if x u i then (-1:ℝ) else 1
    let A := fun S ↦ E (fun u ↦ dist (x u) S)
    let B := fun S ↦ E (fun u ↦ (dist (x u) S)^2)
    let K := fun i j ↦ if i=j then 1 else (B {i,j}-B {i}-B {j}+B ∅)/2
    (∀ i,A {i}-A ∅=E (fun u ↦ z u i)) ∧ (∀ i j,K i j=E (fun u ↦ z u i*z u j)) ∧
      ∀ S,A S=A ∅+∑ i ∈ S,(A {i}-A ∅) ∧
        B S=B ∅+(∑ i ∈ S,(B {i}-B ∅-1))+(∑ i ∈ S,∑ j ∈ S,K i j) := by
  classical
  intro E z A B K
  let d := fun u ↦ dist (x u) ∅
  have changeD u (S : Finset I) : dist (x u) S=d u+∑ i ∈ S,z u i := by
    have cell i : (if x u i=decide (i ∈ S) then (0:ℝ) else 1)=
        (if x u i=false then 0 else 1)+(if i ∈ S then z u i else 0) := by
      by_cases h : i ∈ S <;> cases eq : x u i <;> simp [z,eq,h]
    dsimp only [d,dist]; simp_rw [cell,sum_add_distrib]; simp
  have single u i : dist (x u) {i}=d u+z u i := by rw [changeD]; simp
  have sqz u i : (z u i)^2=1 := by dsimp [z]; cases x u i <;> norm_num
  have first i : A {i}-A ∅=E (fun u ↦ z u i) := by
    dsimp only [A,E]; rw [← sum_sub_distrib]; apply sum_congr rfl; intro u _
    rw [single]; dsimp [d]; ring
  have pair i j : K i j=E (fun u ↦ z u i*z u j) := by
    by_cases h : i=j
    · subst j; dsimp only [K,E]; simp_rw [← sq,sqz,mul_one,mass]; simp
    · dsimp only [K,B,E]; rw [ite_eq_right h]; apply (div_eq_iff (by norm_num : (2:ℝ)≠0)).mpr
      rw [← sum_sub_distrib,← sum_sub_distrib,← sum_add_distrib,sum_mul]
      apply sum_congr rfl; intro u _
      rw [changeD u {i,j},single,single]; simp [h]; dsimp only [d]; ring
  refine ⟨first,pair,?_⟩; intro S
  constructor
  · simp_rw [first]; dsimp only [A,E]; simp_rw [changeD _ S,mul_add,mul_sum,sum_add_distrib]
    rw [sum_comm (f := fun u i ↦ p u*z u i)]
  · have cross i : B {i}-B ∅-1=E (fun u ↦ 2*d u*z u i) := by
      dsimp only [B,E]; rw [← mass,← sum_sub_distrib,← sum_sub_distrib]
      apply sum_congr rfl; intro u _
      rw [single]; change p u*(d u+z u i)^2-p u*(d u)^2-p u=_; linear_combination p u*sqz u i
    have cell u : p u*(dist (x u) S)^2=p u*(d u)^2+
        (∑ i ∈ S,p u*(2*d u*z u i))+(∑ i ∈ S,∑ j ∈ S,p u*(z u i*z u j)) := by
      rw [changeD]; simp_rw [← mul_sum]; rw [← sum_mul]; ring
    simp_rw [cross,pair]; dsimp only [B,E]; simp_rw [cell,sum_add_distrib]
    rw [sum_comm (f := fun u i ↦ p u*(2*d u*z u i)),
      sum_comm (f := fun u i ↦ ∑ j ∈ S,p u*(z u i*z u j))]
    congr 1; apply sum_congr rfl; intro i _; rw [sum_comm]

end MathlibExt.InformationTheory.HammingProbePairMoments
