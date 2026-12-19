/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset
open scoped BigOperators

/-- **Eight visible capture histories identify the missed fraction in a two-class law.**
Four capture indicators are independent within each of two latent classes of positive
weight, with every capture probability strictly interior. For each pair of consecutive
lists retain the three patterns $00,01,11$. The resulting table is seen after deletion
of the globally empty history and normalization over all fifteen visible histories.
If lists one and three each distinguish the two classes, the lower two-by-two minor
of the visible table is nonzero. The determinant completion therefore identifies
the odds of being entirely missed, hence the untruncated missed fraction, from just
eight visible entries; no identification of the individual class parameters is assumed.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 8.24, p. 237, specifies independent bits with different biases.
Identification of an unseen cell after mixing two such four-bit capture laws is proved here. -/
theorem four_list_unseen_corner (t : ℝ) (ht : t ∈ Set.Ioo 0 1)
    (a b c d A B C D : ℝ) (ha : a ∈ Set.Ioo 0 1) (hb : b ∈ Set.Ioo 0 1)
    (hc : c ∈ Set.Ioo 0 1) (hd : d ∈ Set.Ioo 0 1) (hA : A ∈ Set.Ioo 0 1)
    (hB : B ∈ Set.Ioo 0 1) (hC : C ∈ Set.Ioo 0 1) (hD : D ∈ Set.Ioo 0 1)
    (sep1 : a ≠ A) (sep3 : c ≠ C) :
    let row := fun (u v : ℝ) => (![ (1-u)*(1-v),(1-u)*v,u*v] : Fin 3 → ℝ)
    let P := fun i j => t*row a b i*row c d j+(1-t)*row A B i*row C D j
    let z := P 0 0; let S := fun i j => P i j/(1-z)
    let M := fun (i j : Fin 3) => S 1 i*S 2 j-S 1 j*S 2 i
    let x := (S 0 1*M 0 2-S 0 2*M 0 1)/M 1 2
    0<z ∧ z<1 ∧ M 1 2≠0 ∧ x=z/(1-z) ∧ z=x/(1+x) ∧
      ∀ u : ℝ,u*M 1 2-S 0 1*M 0 2+S 0 2*M 0 1=0 ↔ u=x := by
  intro row P z S M x
  have small (u v : ℝ) (pu : u∈Set.Ioo 0 1) (pv : v∈Set.Ioo 0 1) :
      (1-u)*(1-v)∈Set.Ioo (0:ℝ) 1 := ⟨mul_pos (sub_pos.mpr pu.2) (sub_pos.mpr pv.2),
      by have lt : 1-u<1 := by linarith only [pu.1]
         nlinarith only [mul_lt_mul_of_pos_right lt (sub_pos.mpr pv.2),pv.1]⟩
  have pos4 (u v : ℝ) (pu : u∈Set.Ioo 0 1) (pv : v∈Set.Ioo 0 1) : u*v∈Set.Ioo (0:ℝ) 1 :=
    ⟨mul_pos pu.1 pv.1,(mul_lt_mul_of_pos_right pu.2 pv.1).trans_le (by linarith only [pv.2])⟩
  have left := pos4 _ _ (small _ _ ha hb) (small _ _ hc hd)
  have right := pos4 _ _ (small _ _ hA hB) (small _ _ hC hD)
  have pz : 0<z := by
    change 0<t*((1-a)*(1-b))*((1-c)*(1-d))+(1-t)*((1-A)*(1-B))*((1-C)*(1-D))
    nlinarith only [mul_pos ht.1 left.1,mul_pos (sub_pos.mpr ht.2) right.1]
  have z1 : z<1 := by
    change t*((1-a)*(1-b))*((1-c)*(1-d))+(1-t)*((1-A)*(1-B))*((1-C)*(1-D))<1
    nlinarith only [mul_lt_mul_of_pos_left left.2 ht.1,
      mul_lt_mul_of_pos_left right.2 (sub_pos.mpr ht.2)]
  have pn := (sub_pos.mpr z1).ne'; let w := t/(1-z); let v := (1-t)/(1-z)
  have e i j : S i j=w*row a b i*row c d j+v*row A B i*row C D j := by
    dsimp only [S,P,w,v]; ring
  let U := row a b; let V := row A B; let L := row c d; let R := row C D
  let minor := fun i j => L i*R j-L j*R i
  have det i j : M i j=w*v*(U 1*V 2-U 2*V 1)*minor i j := by
    dsimp only [M]; simp_rw [e]; dsimp only [U,V,minor,L,R]; ring
  have rowdet : U 1*V 2-U 2*V 1=b*B*(A-a) := by dsimp [U,V,row]; ring
  have coldet : minor 1 2=d*D*(C-c) := by dsimp [minor,L,R,row]; ring
  have nz : M 1 2≠0 := by
    rw [det,rowdet,coldet]; dsimp only [w,v]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero
      (div_ne_zero ht.1.ne' pn) (div_ne_zero (sub_pos.mpr ht.2).ne' pn))
      (mul_ne_zero (mul_ne_zero hb.1.ne' hB.1.ne') (sub_ne_zero.mpr sep1.symm)))
      (mul_ne_zero (mul_ne_zero hd.1.ne' hD.1.ne') (sub_ne_zero.mpr sep3.symm))
  have vanish : S 0 0*M 1 2-S 0 1*M 0 2+S 0 2*M 0 1=0 := by
    simp_rw [det,e]; dsimp only [minor,U,V,L,R]; ring
  have val : x=z/(1-z) := by apply (div_eq_iff nz).mpr; change _=S 0 0*M 1 2; linarith only [vanish]
  refine ⟨pz,z1,nz,val,?_,fun u => ?_⟩
  · rw [val]; field_simp [pn]; ring
  · rw [val]; change (_ ↔ u=S 0 0); constructor
    · intro u0; apply mul_right_cancel₀ nz; linarith only [u0,vanish]
    · rintro rfl; exact vanish

end MathlibExt.Probability
