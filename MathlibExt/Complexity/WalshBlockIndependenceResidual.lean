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

/-- **The block-independence residual is exactly a sum of mixed Walsh defects.**
For a joint density relative to two uniform bit blocks, form the product of its actual
marginals. Its squared distance from the joint density is the sum of the squared differences
between joint coefficients and products of marginal coefficients. The terms with an empty
label vanish. Factorization at all nonempty label pairs therefore characterizes independence.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 1.20, p. 29, defines densities relative to the uniform cube
law, and the Plancherel formula on p. 26 identifies cube inner products with coefficient dot
products. The two-block independence criterion and exact squared distance from the product of
the actual marginals are proved here. -/
theorem walsh_block_independence_residual {m n : ℕ} (d : BoolCube m → BoolCube n → ℝ)
    (hd : ∀ x y, 0 ≤ d x y) (mass : (𝔼 x, 𝔼 y, d x y) = 1) :
    let p := fun x => 𝔼 y,d x y
    let q := fun y => 𝔼 x,d x y
    let c := fun S T => 𝔼 x,𝔼 y,d x y*cubeChi m S x*cubeChi n T y
    let e := fun S T => c S T-boolFourierCoeff m p S*boolFourierCoeff n q T
    (∀ x,0≤p x) ∧ (∀ y,0≤q y) ∧ (𝔼 x,p x)=1 ∧ (𝔼 y,q y)=1 ∧
      (𝔼 x,𝔼 y,(d x y-p x*q y)^2)=
        ∑ S : Finset (Fin m) with S≠∅,∑ T : Finset (Fin n) with T≠∅,e S T^2 ∧
      ((∀ x y,d x y=p x*q y) ↔
        ∀ S : Finset (Fin m),S.Nonempty → ∀ T : Finset (Fin n),T.Nonempty → e S T=0) := by
  classical
  intro p q c e
  let r := fun x y => d x y-p x*q y
  have mq : (𝔼 y,q y)=1 := by dsimp only [q]; rw [expect_comm]; exact mass
  have cf S T : boolFourierCoeff m (fun x => boolFourierCoeff n (r x) T) S=e S T := by
    dsimp only [r]; simp_rw [boolFourierCoeff_sub,boolFourierCoeff_const_mul]
    dsimp only [c,e]
    have fst : boolFourierCoeff m (fun x => boolFourierCoeff n (d x) T) S=
        𝔼 x,𝔼 y,d x y*cubeChi m S x*cubeChi n T y := by
      simp_rw [boolFourierCoeff_eq_expect,expect_mul]; apply expect_congr rfl; intro x _
      apply expect_congr rfl; intro y _; ring
    rw [fst]; congr 1
    rw [boolFourierCoeff_eq_expect]
    simp_rw [mul_right_comm (p _),←expect_mul,boolFourierCoeff_eq_expect]
  have zeroL T : e ∅ T=0 := by
    have pm : boolFourierCoeff m p ∅=1 := (expect_eq_boolFourierCoeff_empty p).symm.trans mass
    dsimp only [e,c]; rw [pm,one_mul]; simp_rw [cubeChi_empty,mul_one]; dsimp only [q]
    rw [boolFourierCoeff_eq_expect]; simp_rw [expect_mul]; rw [expect_comm]; exact sub_self _
  have zeroR S : e S ∅=0 := by
    have qm : boolFourierCoeff n q ∅=1 := (expect_eq_boolFourierCoeff_empty q).symm.trans mq
    dsimp only [e,c]; rw [qm,mul_one]; simp_rw [cubeChi_empty,mul_one,←expect_mul]; dsimp only [p]
    rw [boolFourierCoeff_eq_expect,sub_self]
  have all : (𝔼 x,𝔼 y,r x y^2)=∑ S,∑ T,e S T^2 := by
    simp_rw [expect_sq_eq_sum_boolFourierCoeff_sq,expect_sum_comm,
      expect_sq_eq_sum_boolFourierCoeff_sq,cf]; rw [sum_comm]
  have prune : (∑ S : Finset (Fin m),∑ T : Finset (Fin n),e S T^2)=
      ∑ S : Finset (Fin m) with S≠∅,∑ T : Finset (Fin n) with T≠∅,e S T^2 := by
    simp_rw [sum_filter]; apply sum_congr rfl; intro S _; by_cases l : S=∅
    · simp [l,zeroL]
    · rw [ite_eq_left l]; apply sum_congr rfl; intro T _; by_cases t : T=∅ <;> simp [t,zeroR]
  refine ⟨fun x => expect_nonneg (fun y _ => hd x y),
    fun y => expect_nonneg (fun x _ => hd x y),mass,mq,all.trans prune,?_⟩
  have van : (𝔼 x,𝔼 y,r x y^2)=0 ↔ ∀ x y,d x y=p x*q y := by
    rw [Finset.expect_eq_zero_iff_of_nonneg fun x _ => expect_nonneg fun y _ => sq_nonneg _]
    simp only [mem_univ,true_implies]; apply forall_congr'; intro x
    rw [Finset.expect_eq_zero_iff_of_nonneg fun y _ => sq_nonneg _]; simp [r,sub_eq_zero]
  rw [←van,all,prune,sum_eq_zero_iff_of_nonneg fun S _ => sum_nonneg fun T _ => sq_nonneg _]
  simp only [mem_filter,mem_univ,true_and,nonempty_iff_ne_empty,
    sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _),sq_eq_zero_iff]

end BooleanCube
