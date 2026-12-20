/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
import Mathlib.Tactic

@[expose] public section
namespace BooleanCube
open Finset
open scoped BigOperators

private lemma edgeParity (a : Fin 5 → ℝ) (S : Finset (Fin 5)) :
    (∑ x : BoolCube 5,(∏ i,(1+a i*cubeVal (x i))/2)*cubeChi 5 S x)=∏ i∈S,a i := by
  classical
  let g := fun i (v : Bool) => ((1+a i*cubeVal v)/2)*(if i∈S then cubeVal v else 1)
  have point x : (∏ i,(1+a i*cubeVal (x i))/2)*cubeChi 5 S x=∏ i,g i (x i) := by
    dsimp only [g,cubeChi]; rw [prod_mul_distrib,prod_ite_mem_eq]
  simp_rw [point]; rw [←Fintype.piFinset_univ,sum_prod_piFinset]
  have bit i : (∑ v : Bool,g i v)=if i∈S then a i else 1 := by
    by_cases h : i∈S <;> simp [g,h] <;> ring
  simp_rw [bit]; rw [prod_ite_mem_eq]

/-- **Positive edge correlations identify the split and edge means of a four-leaf sign tree.**
Number the pendant edges $0,1,2,3$ with $0,1$ on one side of interior edge $4$. Give the five
edges independent $\pm1$ signs with means $a_i$, and let leaf $i$ carry the product of the edge
signs on its path from the vertex joining leaves $0$ and $1$. Assume all five edge means are
positive, at most one, and the interior mean is less than one. The edge-sign law is then a
probability weight. The product of the two within-side pair correlations exceeds the other two
matching products, which are equal. A cross matching product divided by the within-side product
is the squared interior mean. The five edge means are uniquely determined, among edge-mean
vectors with all five entries positive, by the six pair moments.

Source: T. Warnow,
[*Computational Phylogenetics*](https://tandy.cs.illinois.edu/warnow-textbook-chapter1.pdf),
Chapter 1, §1.3.2, pp. 15–18: under the Cavender–Farris–Neyman model the distances
$-\frac12\ln(1-2p(i,j))$ are additive along tree paths, the Four Point Method selects the split
with the strictly smallest pairwise sum, and exact distances determine the branch lengths. Here
the correlations $1-2p(i,j)$ are written as products of the edge means. R. O'Donnell,
[*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1), May 2021 arXiv edition,
Definition 1.2, p. 23, expresses parity observables by sign multiplication. -/
theorem four_leaf_sign_tree_identification (a : Fin 5 → ℝ) (pos : ∀ i, 0 < a i)
    (bounded : ∀ i, a i ≤ 1) (internal : a 4 < 1) :
    let W := fun (w : Fin 5 → ℝ) (x : BoolCube 5) => ∏ i,(1+w i*cubeVal (x i))/2
    let leaf := fun (x : BoolCube 5) (i : Fin 4) => cubeVal (x i.castSucc)*
      (if i.val<2 then 1 else cubeVal (x 4))
    let c := fun w (i j : Fin 4) => ∑ x,W w x*(leaf x i*leaf x j)
    let A := c a 0 1*c a 2 3; let B := c a 0 2*c a 1 3; let C := c a 0 3*c a 1 2
    (∀ x,0≤W a x) ∧ (∑ x,W a x)=1 ∧ B=C ∧ B<A ∧ B/A=(a 4)^2 ∧
      ∀ b : Fin 5 → ℝ,(∀ i,0<b i) → (∀ i j,i≠j → c b i j=c a i j) → b=a := by
  classical
  intro W leaf c A B C
  let path : Fin 4 → Fin 4 → Finset (Fin 5) := fun (i j : Fin 4) =>
    if (i.val<2)=(j.val<2) then {i.castSucc,j.castSucc}
    else {i.castSucc,j.castSucc,4}
  have formula w (i j : Fin 4) (ne : i≠j) : c w i j=∏ l∈path i j,w l := by
    dsimp only [c]; rw [←edgeParity]; apply sum_congr rfl; intro x _; congr 1
    fin_cases i <;> fin_cases j <;> norm_num [path,leaf,cubeChi,Fin.castSucc] at * <;>
      cases x 4 <;> simp
  have p01 w : c w 0 1=w 0*w 1 := by rw [formula w 0 1 (by decide)]; norm_num [path,Fin.castSucc]
  have p23 w : c w 2 3=w 2*w 3 := by rw [formula w 2 3 (by decide)]; norm_num [path,Fin.castSucc]
  have cross w (i j : Fin 4) (lo : i.val<2) (hi : 2≤j.val) :
      c w i j=w i.castSucc*w j.castSucc*w 4 := by
    rw [formula w i j (by
      intro e; subst j; omega)]; dsimp [path]
    have ij : i.castSucc≠j.castSucc := by
      intro e; have := congrArg Fin.val e; change i.val=j.val at this; omega
    have i4 : i.castSucc≠4 := by intro eq; have e := congrArg Fin.val eq; change i.val=4 at e; omega
    have j4 : j.castSucc≠4 := by intro eq; have e := congrArg Fin.val eq; change j.val=4 at e; omega
    simp [lo,hi.not_gt,ij,i4,j4,mul_assoc]
  have val w : c w 0 2*c w 1 3=(c w 0 1*c w 2 3)*(w 4)^2 := by
    rw [cross w 0 2 (by decide) (by decide),cross w 1 3 (by decide) (by decide),p01,p23]
    change (w 0*w 2*w 4)*(w 1*w 3*w 4)=_; ring
  have eq : B=C := by
    dsimp only [B,C]
    rw [cross a 0 2 (by decide) (by decide),cross a 1 3 (by decide) (by decide),
      cross a 0 3 (by decide) (by decide),cross a 1 2 (by decide) (by decide)]; ring
  have pA : 0<A := by
    dsimp only [A]; rw [p01,p23]
    exact mul_pos (mul_pos (pos 0) (pos 1)) (mul_pos (pos 2) (pos 3))
  refine ⟨fun x => prod_nonneg (fun i _ => by
      cases e : x i <;> simp <;> linarith only [bounded i,pos i]),?_,eq,?_,?_,?_⟩
  · simpa only [W,cubeChi_empty,mul_one,prod_empty] using edgeParity a ∅
  · dsimp only [B]; rw [val]; change A*(a 4)^2<A
    nlinarith only [mul_pos pA (mul_pos (sub_pos.mpr internal)
      (show 0<1+a 4 by linarith only [pos 4]))]
  · dsimp only [B]; rw [val]; change A*(a 4)^2/A=_; field_simp [pA.ne']
  · intro b pb h
    have core : b 4=a 4 := by
      have e := val b
      rw [h 0 2 (by decide),h 1 3 (by decide),h 0 1 (by decide),h 2 3 (by decide),val] at e
      have s := mul_left_cancel₀ pA.ne' e; nlinarith only [s,pb 4,pos 4]
    have pair (i j : Fin 4) (lo : i.val<2) (hi : 2≤j.val) :
        b i.castSucc*b j.castSucc=a i.castSucc*a j.castSucc := by
      have ij : i≠j := by intro e; subst j; omega
      have e := h i j ij; rw [cross b i j lo hi,cross a i j lo hi,core] at e
      exact mul_right_cancel₀ (pos 4).ne' e
    have e01 := h 0 1 (by decide); rw [p01,p01] at e01
    have l := pair 0 2 (by decide) (by decide); have r := pair 1 2 (by decide) (by decide)
    change b 0*b 2=a 0*a 2 at l; change b 1*b 2=a 1*a 2 at r
    have sq0 : (b 0)^2=(a 0)^2 := by
      apply mul_right_cancel₀ (mul_pos (pos 1) (pos 2)).ne'
      calc
        _=(b 0*b 1)*(b 0*b 2) := by rw [←r]; ring
        _=_ := by rw [e01,l]; ring
    have zero : b 0=a 0 := by nlinarith only [sq0,pb 0,pos 0]
    rw [zero] at e01 l; have s := pair 0 3 (by decide) (by decide)
    change b 0*b 3=a 0*a 3 at s; rw [zero] at s
    funext i; fin_cases i
    · exact zero
    · exact mul_left_cancel₀ (pos 0).ne' e01
    · exact mul_left_cancel₀ (pos 0).ne' l
    · exact mul_left_cancel₀ (pos 0).ne' s
    · exact core

end BooleanCube
