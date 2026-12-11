/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeConvolution
import MathlibExt.Analysis.Fourier.BooleanCubeBLR
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube
open Finset
open scoped BigOperators

/-- **Adjacent spectral triple products recover a full-support cube score up to translation.**
Assume every Walsh coefficient of $f$ is nonzero. A real table $g$ is a translate of $f$
exactly when their coefficient magnitudes match and the products at $S,\{i\},S\cup\{i\}$
agree whenever $i\notin S$, with their constant coefficients also equal. The translating
point is unique, since its bits are fixed by the singleton coefficient ratios.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Fact 3.25, p. 78, states the multiplier of a Walsh coefficient under
input translation. The converse identification from magnitudes and the specified adjacent triple
products for real tables with nowhere-zero spectrum is proved here. -/
theorem walsh_translation_phase_recovery {n : ℕ} (f g : BoolCube n → ℝ)
    (full : ∀ S, boolFourierCoeff n f S ≠ 0) :
    let c := boolFourierCoeff n f
    let d := boolFourierCoeff n g
    (∃! z : BoolCube n, g=fun x => f (cubeMul x z)) ↔ d ∅=c ∅ ∧ (∀ S, |d S|=|c S|) ∧
      ∀ S (i : Fin n), i∉S → d S*d {i}*d (insert i S)=c S*c {i}*c (insert i S) := by
  classical
  intro c d
  have shift z S : boolFourierCoeff n (fun x => f (cubeMul x z)) S=c S*cubeChi n S z := by
    simp_rw [boolFourierCoeff_eq_expect]
    rw [←expect_comp_cubeMul (fun x => f (cubeMul x z)*cubeChi n S x) z]
    simp only [cubeMul_cubeMul_self,cubeChi_cubeMul]
    simp_rw [←mul_assoc,←expect_mul,←boolFourierCoeff_eq_expect]; rfl
  constructor
  · rintro ⟨z,eq,_⟩
    have cf S : d S=c S*cubeChi n S z := by dsimp only [d]; rw [eq]; exact shift z S
    refine ⟨by simp [cf],fun S => by
      rw [cf,abs_mul]; rcases cubeChi_eq_one_or_neg_one S z with h|h <;> simp [h],?_⟩
    intro S i hi; simp_rw [cf]
    have ins : cubeChi n (insert i S) z=cubeVal (z i)*cubeChi n S z := prod_insert hi
    rw [ins,cubeChi_singleton]; have h := cubeChi_mul_self n S z; have b := cubeVal_mul_self (z i)
    calc _ = c S*c {i}*c (insert i S)*(cubeChi n S z*cubeChi n S z)*
        (cubeVal (z i)*cubeVal (z i)) := by ring
         _ = _ := by rw [h,b]; ring
  · rintro ⟨empty,mag,triple⟩
    let r := fun S => d S/c S
    have sign S : r S=1 ∨ r S= -1 := by
      dsimp only [r]
      rcases abs_eq_abs.mp (mag S) with h|h <;> rw [h] <;> simp [show c S≠0 from full S]
    have cf S : d S=c S*r S := by dsimp only [r]; field_simp [show c S≠0 from full S]
    let z : BoolCube n := fun i => decide (r {i}=1)
    have bit i : cubeVal (z i)=r {i} := by rcases sign {i} with h|h <;> norm_num [z,h]
    have char S : r S=cubeChi n S z := by
      induction S using Finset.induction_on with
      | empty => simp [r,empty,show c ∅≠0 from full ∅]
      | @insert i S hi ih =>
        have h := triple S i hi; simp only [cf S,cf {i},cf (insert i S)] at h
        have e : r S*r {i}*r (insert i S)=1 := by
          apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (full S) (full {i})) (full (insert i S)))
          change c S*c {i}*c (insert i S)*_=c S*c {i}*c (insert i S)*1; linarith only [h]
        rw [show cubeChi n (insert i S) z=cubeVal (z i)*cubeChi n S z from prod_insert hi,bit,←ih]
        rcases sign S with h|h <;> rcases sign {i} with b|b <;> rw [h,b] at e ⊢ <;> linarith
    have eq : g=fun x => f (cubeMul x z) := by
      apply boolFourierCoeff_injective; funext S; rw [shift]; exact (cf S).trans (by rw [char])
    refine ⟨z,eq,?_⟩; intro y hy; funext i
    have h := congrArg (fun h => boolFourierCoeff n h {i}) (hy.symm.trans eq)
    change boolFourierCoeff n (fun x => f (cubeMul x y)) {i}=_ at h
    simp only [shift,cubeChi_singleton] at h; have e := mul_left_cancel₀ (full {i}) h
    cases a : y i <;> cases b : z i <;> first | rfl | norm_num [a,b] at e

end BooleanCube
