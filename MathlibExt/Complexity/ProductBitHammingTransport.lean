/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Probability
open Finset

/-- **Weighted Hamming transport between product bit laws costs the marginal gaps.**
For independent Bernoulli coordinates with respective success probabilities $p_i,q_i$,
the least expected cost over all couplings is $\sum_i w_i|p_i-q_i|$ when disagreeing at
coordinate $i$ costs $w_i\ge0$. It is attained by independently coupling each pair of bits
with the largest possible overlap. The probabilities may include zero and one.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 2.40, p. 53, gives independent bit-flip probabilities for a
cube noise row. The minimum expected weighted Hamming distance between arbitrary finite product
bit laws and an attaining coupling are proved here; taking two noise rows is a specialization. -/
theorem product_bit_hamming_transport {I : Type*} [Fintype I] [DecidableEq I] (p q w : I → ℝ)
    (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) (hq : ∀ i, q i ∈ Set.Icc (0 : ℝ) 1)
    (hw : ∀ i, 0 ≤ w i) :
    let bit := fun (r : ℝ) (a : Bool) => if a then r else 1-r
    let law := fun (r : I → ℝ) (x : I → Bool) => ∏ i, bit (r i) (x i)
    let ok := fun J : (I → Bool) → (I → Bool) → ℝ => (∀ x y, 0 ≤ J x y) ∧
      (∀ x, (∑ y,J x y)=law p x) ∧ (∀ y, (∑ x,J x y)=law q y)
    let d := fun (x y : I → Bool) => ∑ i, if x i=y i then 0 else w i
    IsLeast {v : ℝ | ∃ J, ok J ∧ v=∑ x,∑ y,J x y*d x y} (∑ i,w i*|p i-q i|) := by
  classical
  intro bit law ok d
  let T : Bool → ℝ := fun b => if b then 1 else 0
  let miss := fun (x y : I → Bool) i => if x i=y i then (0:ℝ) else 1
  let cost := fun (J : (I → Bool) → (I → Bool) → ℝ) i => ∑ x,∑ y,J x y*miss x y i
  have linear J : (∑ x,∑ y,J x y*d x y)=∑ i,w i*cost J i := by
    have e x y : J x y*d x y=∑ i,w i*(J x y*miss x y i) := by
      dsimp [d]; rw [mul_sum]; apply sum_congr rfl; intro i _
      by_cases h : x i=y i <;> simp [miss,h,mul_comm]
    have row x : (∑ y,J x y*d x y)=∑ i,∑ y,w i*(J x y*miss x y i) := by
      simp_rw [e]; rw [sum_comm]
    simp_rw [row]; rw [sum_comm]; dsimp only [cost]; simp_rw [mul_sum]
  have prodAt (k : I → Bool → ℝ) (j : I) (v : Bool → ℝ) :
      (∑ x : I → Bool,(∏ i,k i (x i))*v (x j))=
        (∑ b : Bool,k j b*v b)*(∏ i ∈ univ.erase j,∑ b : Bool,k i b) := by
    let g := fun i b => k i b*(if i=j then v b else 1)
    have e (x : I → Bool) : (∏ i,k i (x i))*v (x j)=∏ i,g i (x i) := by
      dsimp only [g]; rw [prod_mul_distrib]; simp
    simp_rw [e]; rw [←Fintype.prod_sum g,←prod_erase_mul _ _ (mem_univ j)]; dsimp only [g]
    simp only [ite_true]; rw [mul_comm]; congr 1; apply prod_congr rfl; intro i hi
    simp [ne_of_mem_erase hi]
  have marg (r : I → ℝ) i : (∑ x,law r x*T (x i))=r i := by
    rw [prodAt]; simp [bit,T]
  let C := fun i (a b : Bool) => if a then (if b then min (p i) (q i) else p i-min (p i) (q i))
    else (if b then q i-min (p i) (q i) else 1-max (p i) (q i))
  have row i a : (∑ b,C i a b)=bit (p i) a := by
    cases a <;> simp [C,bit,min_def,max_def]; split_ifs <;> linarith
  have col i b : (∑ a,C i a b)=bit (q i) b := by
    cases b <;> simp [C,bit,min_def,max_def]; split_ifs <;> linarith
  let J := fun (x y : I → Bool) => ∏ i,C i (x i) (y i)
  have jj : ok J := by
    refine ⟨fun x y => prod_nonneg fun i _ => ?_,?_,?_⟩
    · have h1 := hp i; have h2 := hq i
      cases x i <;> cases y i <;> simp [C,min_def,max_def] <;>
        split_ifs <;> linarith [h1.1,h1.2,h2.1,h2.2]
    · intro x; dsimp only [J,law]; rw [←Fintype.prod_sum (fun i b => C i (x i) b)]; simp_rw [row]
    · intro y; dsimp only [J,law]; rw [←Fintype.prod_sum (fun i b => C i b (y i))]; simp_rw [col]
  have project (Z : (I → Bool) → (I → Bool) → ℝ) (hZ : ok Z) i :
      (∑ x,∑ y,Z x y*(T (x i)-T (y i)))=p i-q i := by
    simp_rw [mul_sub,sum_sub_distrib,←sum_mul,hZ.2.1]; rw [marg,sum_comm]
    simp_rw [←sum_mul,hZ.2.2,marg]
  have absval x y i : |T (x i)-T (y i)|=miss x y i := by
    dsimp only [miss]; cases x i <;> cases y i <;> norm_num [T]
  have lb Z (hZ : ok Z) i : |p i-q i| ≤ cost Z i := by
    rw [←project Z hZ i]; dsimp only [cost]; apply (abs_sum_le_sum_abs ..).trans
    apply sum_le_sum; intro x _; apply (abs_sum_le_sum_abs ..).trans; apply sum_le_sum; intro y _
    rw [abs_mul,abs_of_nonneg (hZ.1 x y),absval]
  have attain i : cost J i=|p i-q i| := by
    have same (x y : I → Bool) : J x y*miss x y i =
        (if p i ≤ q i then -(J x y*(T (x i)-T (y i))) else J x y*(T (x i)-T (y i))) := by
      by_cases le : p i ≤ q i
      · rw [ite_eq_left le]; cases u : x i <;> cases v : y i <;> simp [miss,T,u,v]
        have zero : J x y=0 := prod_eq_zero (mem_univ i) (by simp [C,u,v,min_eq_left le])
        simp [zero]
      · rw [ite_eq_right le]; cases u : x i <;> cases v : y i <;> simp [miss,T,u,v]
        have zero : J x y=0 := prod_eq_zero (mem_univ i)
          (by simp [C,u,v,min_eq_right (le_of_not_ge le)])
        simp [zero]
    dsimp only [cost]; simp_rw [same]; by_cases le : p i ≤ q i
    · simp only [le,ite_true,sum_neg_distrib,project J jj]; rw [abs_of_nonpos (sub_nonpos.mpr le)]
    · simp only [le,ite_false,project J jj]; rw [abs_of_nonneg (by linarith : 0 ≤ p i-q i)]
  refine ⟨⟨J,jj,by simp_rw [linear,attain]⟩,?_⟩; rintro v ⟨Z,hZ,rfl⟩
  rw [linear]; exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (lb Z hZ i) (hw i)

end MathlibExt.Probability
