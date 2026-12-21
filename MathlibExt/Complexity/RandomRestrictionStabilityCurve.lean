/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeNoiseStability
import MathlibExt.Complexity.FourierBucketMoments
import Mathlib.Tactic

@[expose] public section
namespace BooleanCube
open Finset
open scoped BigOperators

private lemma sqFiber {n : ℕ} (c : Finset (Fin n) → ℝ) (A S T : Finset (Fin n)) :
    (∑ U : Finset (Fin n),if U∩A=S ∧ U\A=T then c U else 0)^2=
    ∑ U : Finset (Fin n),if U∩A=S ∧ U\A=T then c U^2 else 0 := by
  by_cases ex : ∃ U : Finset (Fin n),U∩A=S ∧ U\A=T
  · obtain ⟨U,u,v⟩ := ex
    have unique V (e : V∩A=S ∧ V\A=T) : V=U := by
      have j := e.1.trans u.symm; have k := e.2.trans v.symm
      ext i; by_cases h : i∈A
      · simpa [h] using Finset.ext_iff.mp j i
      · simpa [h] using Finset.ext_iff.mp k i
    simp_rw [show ∀ V : Finset (Fin n),(V∩A=S ∧ V\A=T) ↔ V=U from
      fun V => ⟨unique V,fun e => e ▸ ⟨u,v⟩⟩,sum_ite_eq',mem_univ,ite_true]
  · have none V : ¬(V∩A=S ∧ V\A=T) := fun h => ex ⟨V,h⟩
    simp [none]

private lemma maskedStab {n : ℕ} (f : BoolCube n → ℝ) (A : Finset (Fin n)) (r : ℝ) :
    (𝔼 z : BoolCube n,boolNoiseStab r (fun x => f (fun i => if i∈A then x i else z i)))=
      ∑ U : Finset (Fin n),r^(U∩A).card*boolFourierCoeff n f U^2 := by
  classical
  let g := fun (x z : BoolCube n) => f (fun i => if i∈A then x i else z i)
  let c := boolFourierCoeff n f
  have split (U : Finset (Fin n)) (x z : BoolCube n) :
      cubeChi n U (fun i => if i∈A then x i else z i)=cubeChi n (U∩A) x*cubeChi n (U\A) z := by
    unfold cubeChi; rw [←prod_sdiff (s₁ := U∩A) (s₂ := U)
      (f := fun i => cubeVal (if i∈A then x i else z i)) inter_subset_left,mul_comm]
    rw [show U\(U∩A)=U\A by ext; simp]; congr 1
    · apply prod_congr rfl; intro i hi; rw [ite_eq_left (mem_inter.mp hi).2]
    · apply prod_congr rfl; intro i hi; rw [ite_eq_right (mem_sdiff.mp hi).2]
  have expansion x z : g x z=∑ U,c U*(cubeChi n (U∩A) x*cubeChi n (U\A) z) := by
    dsimp only [g]; rw [←sum_boolFourierCoeff_mul_cubeChi f]; simp_rw [split]; rfl
  have coeff S T : (𝔼 x,𝔼 z,g x z*(cubeChi n S x*cubeChi n T z))=
      ∑ U : Finset (Fin n),if U∩A=S ∧ U\A=T then c U else 0 := by
    have pt U x z : c U*(cubeChi n (U∩A) x*cubeChi n (U\A) z)*(cubeChi n S x*cubeChi n T z)=
        (c U*(cubeChi n (U∩A) x*cubeChi n S x))*(cubeChi n (U\A) z*cubeChi n T z) := by ring
    simp_rw [expansion,sum_mul,pt,expect_sum_comm,←mul_expect,
      ←boolFourierCoeff_eq_expect,boolFourierCoeff_cubeChi,←expect_mul,
      ←mul_expect,←boolFourierCoeff_eq_expect,boolFourierCoeff_cubeChi]
    apply sum_congr rfl; intro U _; split_ifs <;> simp_all
  have fixed S : (𝔼 z,boolFourierCoeff n (fun x => g x z) S^2)=∑ U,if U∩A=S then c U^2 else 0 := by
    rw [(restriction_coefficient_moments g S).2]; simp_rw [coeff,sqFiber]
    rw [sum_comm]; apply sum_congr rfl; intro U _
    by_cases h : U∩A=S <;> simp [h,eq_comm]
  change (𝔼 z,boolNoiseStab r (fun x => g x z))=_
  simp_rw [boolNoiseStab_eq_sum,expect_sum_comm,←mul_expect,fixed,mul_sum]
  rw [sum_comm]; apply sum_congr rfl; intro U _; simp [mul_ite,eq_comm,c]

/-- **Averaging independently restricted stability makes an affine change of correlation.**
For a real-valued table $f$ on $n$ bits and real $p$, let $R(r)$ be the sum over live masks
$z$, with weight $\prod_i w_i$ where $w_i=p$ if bit $i$ is live in $z$ and $w_i=1-p$ otherwise,
of the average over fair signs $y$ for the frozen bits of the stability at $r$ of the restricted
table. For $0\le p\le1$ this is
the random-restriction average: keep every bit live independently with probability $p$ and
freeze each remaining bit to a fair independent sign. For other $p$ it is a signed sum with the
same product weights. For all real $p$ and $r$, $R(r)$ is the stability of $f$ at $1-p+pr$; for
$p>0$ the stability of $f$ at every real $u$ is $R((u-1+p)/p)$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Corollary 3.22, p. 77, gives a second moment for a coefficient after
random fixing, and Theorem 2.49, p. 56, expands stability in levels. The exact affine
substitution for the whole averaged stability curve of independent live-coordinate restrictions
and its inverse at positive retention are proved here. -/
theorem random_restriction_stability_curve {n : ℕ} (f : BoolCube n → ℝ) (p : ℝ) :
    let wt := fun (z : BoolCube n) => ∏ i,if z i then p else 1-p
    let A := fun z : BoolCube n => univ.filter fun i => z i=true
    let R := fun r => ∑ z,wt z*(𝔼 y : BoolCube n,boolNoiseStab r
      (fun x => f (fun i => if i∈A z then x i else y i)))
    (∀ r,R r=boolNoiseStab (1-p+p*r) f) ∧
      (0<p → ∀ u,boolNoiseStab u f=R ((u-1+p)/p)) := by
  classical
  intro wt A R
  have mask (U : Finset (Fin n)) r : (∑ z,wt z*r^(U∩A z).card)=(1-p+p*r)^U.card := by
    let b := fun (i : Fin n) (v : Bool) => (if v then p else 1-p)*(if i∈U ∧ v=true then r else 1)
    have eq z : wt z*r^(U∩A z).card=∏ i,b i (z i) := by
      dsimp only [wt,b]; rw [prod_mul_distrib]; congr 1
      have ident i : (i∈U ∧ z i=true) ↔ i∈U∩A z := by simp [A]
      simp_rw [ident]; rw [prod_ite_mem_eq]; simp
    simp_rw [eq]; rw [←Fintype.piFinset_univ,sum_prod_piFinset]
    have localSum i : (∑ v : Bool,b i v)=if i∈U then 1-p+p*r else 1 := by
      by_cases h : i∈U <;> simp [b,h]; ring
    simp_rw [localSum]; rw [prod_ite_mem_eq]; simp
  have formula r : R r=boolNoiseStab (1-p+p*r) f := by
    dsimp only [R]; simp_rw [maskedStab,mul_sum]; rw [sum_comm,boolNoiseStab_eq_sum]
    apply sum_congr rfl; intro U _; simp_rw [←mul_assoc,←sum_mul,mask]
  refine ⟨formula,fun hp u => ?_⟩; rw [formula]; congr 1; field_simp; ring

end BooleanCube
