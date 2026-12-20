/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeBLR
import Mathlib.Tactic

@[expose] public section
namespace BooleanCube
open Finset
open scoped BigOperators

/-- **Active parity interactions determine exactly the strictly positive spin moments.**
Give each of finitely many parity labels a strength in $[0,1]$, and reweight the uniform
cube by the product of one plus each strength times its character. The normalizer is positive.
A target parity moment is the sum of products of strengths over subfamilies with that target
product character, divided by the analogous sum for the constant character. In particular
all moments are nonnegative, and a moment is positive exactly when positive-strength labels
alone have a subfamily whose product is the target character.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 1.2, p. 23, defines the cube parity characters; Proposition
1.8, p. 25, gives the coefficient formula. For strengths below $1$, nonnegativity of the
moments is, under the substitution $t_i = \tanh K_i$, the first Griffiths inequality in the
many-spin form of Kelly and Sherman (S. Friedli and Y. Velenik, *Statistical Mechanics of
Lattice Systems*, Cambridge University Press, 2017, Theorem 3.49, (3.54), p. 127). The exact
expansion, nonnegativity when some strength equals $1$, and the strict-positivity criterion are
proved here. -/
theorem positive_parity_interaction_moments {n k : ℕ} (A : Fin k → Finset (Fin n))
    (t : Fin k → ℝ) (bounds : ∀ i, t i ∈ Set.Icc (0 : ℝ) 1) :
    let W := fun x : BoolCube n => ∏ i,(1+t i*cubeChi n (A i) x)
    let Z := 𝔼 x,W x
    let valid := fun (U : Finset (Fin k)) S => ∀ x, (∏ i∈U,cubeChi n (A i) x)=cubeChi n S x
    let h := fun S => ∑ U : Finset (Fin k) with valid U S, ∏ i∈U,t i
    (∀ x,0≤W x) ∧ 1≤Z ∧ Z=h ∅ ∧ ∀ S,
      (𝔼 x,(W x/Z)*cubeChi n S x)=h S/Z ∧ 0≤h S/Z ∧
      (0<h S/Z ↔ ∃ U,valid U S ∧ ∀ i∈U,0<t i) := by
  classical
  intro W Z valid h
  let χ := fun U (x : BoolCube n) => ∏ i∈U,cubeChi n (A i) x
  have inner U S : (𝔼 x,χ U x*cubeChi n S x)=if valid U S then 1 else 0 := by
    split_ifs with ok
    · change ∀ x,χ U x=cubeChi n S x at ok; simp_rw [ok,cubeChi_mul_self,Fintype.expect_const]
    · obtain ⟨z,ne⟩ := not_forall.mp ok
      have neq : χ U z*cubeChi n S z≠1 := by
        intro eq; apply ne; change χ U z=cubeChi n S z
        linear_combination cubeChi n S z*eq-χ U z*(cubeChi_mul_self n S z)
      have tr := expect_comp_cubeMul (fun x => χ U x*cubeChi n S x) z
      have step x : χ U (cubeMul x z)*cubeChi n S (cubeMul x z)=
          (χ U x*cubeChi n S x)*(χ U z*cubeChi n S z) := by
        dsimp only [χ]; simp_rw [cubeChi_cubeMul,prod_mul_distrib]; ring
      simp_rw [step,←expect_mul] at tr
      exact (mul_eq_zero.mp (show (𝔼 x,χ U x*cubeChi n S x)*(χ U z*cubeChi n S z-1)=0 by
        linarith only [tr])).resolve_right (sub_ne_zero.mpr neq)
  have coeff S : (𝔼 x,W x*cubeChi n S x)=h S := by
    dsimp only [W]; simp_rw [prod_one_add,powerset_univ,prod_mul_distrib,sum_mul,mul_assoc,
      expect_sum_comm,←mul_expect]
    change (∑ U : Finset (Fin k),(∏ i∈U,t i)*(𝔼 x,χ U x*cubeChi n S x))=_
    simp_rw [inner,mul_ite,mul_one,mul_zero]; rw [←sum_filter]
  have nonneg U : 0≤∏ i∈U,t i := prod_nonneg fun i _ => (bounds i).1
  have norm : Z=h ∅ := by simpa [Z] using coeff ∅
  have z1 : 1≤Z := by
    rw [norm]
    have mem : ∅∈univ.filter (fun U => valid U ∅) := mem_filter.mpr ⟨mem_univ _,by simp [valid]⟩
    simpa only [prod_empty] using single_le_sum (fun U _ => nonneg U) mem
  have posZ := zero_lt_one.trans_le z1
  refine ⟨?_,z1,norm,?_⟩
  · intro x; apply prod_nonneg; intro i _; rcases cubeChi_eq_one_or_neg_one (A i) x with e|e
    · simp [e,(bounds i).1,add_nonneg]
    · simp [e,(bounds i).2]
  · intro S; refine ⟨?_,div_nonneg (sum_nonneg fun U _ => nonneg U) posZ.le,?_⟩
    · simp_rw [div_mul_eq_mul_div,←expect_div,coeff]
    · rw [div_pos_iff_of_pos_right posZ]; constructor
      · intro pos; obtain ⟨U,mem,pu⟩ := (sum_pos_iff_of_nonneg (fun U _ => nonneg U)).mp pos
        exact ⟨U,(mem_filter.mp mem).2,fun i hi =>
          lt_of_le_of_ne (bounds i).1 (fun e => pu.ne' (prod_eq_zero hi e.symm))⟩
      · rintro ⟨U,ok,act⟩
        exact sum_pos' (fun U _ => nonneg U) ⟨U,mem_filter.mpr ⟨mem_univ _,ok⟩,prod_pos act⟩

end BooleanCube
