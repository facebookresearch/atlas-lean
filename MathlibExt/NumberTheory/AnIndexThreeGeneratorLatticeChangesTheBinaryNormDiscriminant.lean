/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Zsqrtd.Basic
public import MathlibExt.NumberTheory.QuadraticForms.Reduced
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.GroupTheory.Index
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.Tactic

/-! # Norm forms of an ideal basis and an index-three generator lattice -/

namespace MetaMathlibExt
open Ideal
private abbrev R := Zsqrtd (-5)
private abbrev good (x y : ℤ) : R := ⟨7*x+3*y,y⟩
private abbrev bad (x y : ℤ) : R := ⟨7*x+2*y,3*y⟩
private def I : Ideal R := span {⟨7,0⟩,⟨2,3⟩}
private def H : Submodule ℤ R := Submodule.span ℤ {⟨7,0⟩,⟨2,3⟩}
private lemma lat (z : R) : z∈I ↔ ∃ x y, good x y=z := by
  rw [I,mem_span_pair]; constructor
  · rintro ⟨⟨i,j⟩,⟨k,l⟩,rfl⟩; exact ⟨i-3*j-k-3*l,7*j+3*k+2*l,by apply Zsqrtd.ext <;> dsimp <;> ring⟩
  · rintro ⟨x,y,rfl⟩; refine ⟨⟨x-y,-2*y⟩,⟨5*y,0⟩,?_⟩; apply Zsqrtd.ext <;> dsimp <;> ring
private lemma sublat (z : R) : z∈H ↔ ∃ x y, bad x y=z := by
  rw [H,Submodule.mem_span_pair]; simp_rw [zsmul_eq_mul]
  have eq (x y : ℤ) : (x:R)*⟨7,0⟩+y*⟨2,3⟩=bad x y := by apply Zsqrtd.ext <;> simp <;> ring
  simp_rw [eq]
private lemma index : H.toAddSubgroup.relIndex I.toAddSubgroup=3 := by
  let f : I →+ ZMod 3 :=
    { toFun z := (z.val.im:ZMod 3)
      map_zero' := rfl
      map_add' := fun x y ↦ Int.cast_add .. }
  have ker : H.toAddSubgroup.addSubgroupOf I.toAddSubgroup=f.ker := by
    ext z; change z.val∈H ↔ (z.val.im:ZMod 3)=0; rw [sublat,ZMod.intCast_zmod_eq_zero_iff_dvd]
    obtain ⟨i,j,E⟩ := (lat _).mp z.property; rw [← E]; constructor
    · rintro ⟨u,v,J⟩; exact ⟨v,(congrArg Zsqrtd.im J).symm⟩
    · rintro ⟨k,K⟩; change j=3*k at K; rw [K]; exact ⟨i+k,k,by apply Zsqrtd.ext <;> dsimp; ring⟩
  have onto : Function.Surjective f := by
    intro z; obtain ⟨i,rfl⟩ := ZMod.intCast_surjective z
    exact ⟨⟨good 0 i,(lat _).mpr ⟨0,i,rfl⟩⟩,rfl⟩
  rw [AddSubgroup.relIndex,ker,AddSubgroup.index_eq_card]
  exact (Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective f onto).toEquiv).trans
    (Nat.card_zmod 3)
private lemma large (x y : ℤ) : 7*x^2+4*x*y+7*y^2≠2 := by
  intro h; have H : 5*x^2+5*y^2+2*(x+y)^2=2 := by linear_combination h
  have X : x=0 := by
    by_contra n; have pos := sq_pos_of_ne_zero n; nlinarith [sq_nonneg y,sq_nonneg (x+y)]
  rw [X] at H; simp only [zero_pow (by decide : 2≠0),mul_zero,zero_add] at H; omega

/-- **Two ideal generators span an index-three sublattice and change the norm discriminant.**
In the order of radicand $-5$, the ideal generators $7,2+3s$ are not an additive basis.
The correct basis $7,3+s$ gives discriminant $-20$ rather than $-180$ at the same normalization.

Source: K. Conrad, [*Ideal classes and matrix conjugation over ℤ*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/matrixconj.pdf),
Example 3.1, p. 7. The index, normalized forms, reduction and discriminants are derived here. -/
public theorem an_index_three_generator_lattice_changes_the_binary_norm_discriminant :
    let R := Zsqrtd (-5); let I : Ideal R := span {⟨7,0⟩,⟨2,3⟩}
    let H := Submodule.span ℤ ({⟨7,0⟩,⟨2,3⟩} : Set R)
    let g (x y : ℤ) := 7*x^2+6*x*y+2*y^2; let h (x y : ℤ) := 7*x^2+4*x*y+7*y^2
    (∀ z : R, z∈I ↔ ∃ x y : ℤ, (⟨7*x+3*y,y⟩:R)=z) ∧
    (∀ z : R, z∈H ↔ ∃ x y : ℤ, (⟨7*x+2*y,3*y⟩:R)=z) ∧ H.toAddSubgroup≤I.toAddSubgroup ∧
    H.toAddSubgroup.relIndex I.toAddSubgroup=3 ∧ discrim (7:ℤ) 6 2= -20 ∧ discrim (7:ℤ) 4 7= -180 ∧
    BinaryQuadraticForm.IsGaussReduced 2 2 3 ∧
    Matrix.det (!![-2,-1;1,0] : Matrix (Fin 2) (Fin 2) ℤ)=1 ∧
    (∀ x y, (⟨7*x+3*y,y⟩:R).norm=7*g x y ∧ (⟨7*x+2*y,3*y⟩:R).norm=7*h x y ∧
      h x y=g (x-y) (3*y) ∧ g x y=2*(-2*x-y)^2+2*(-2*x-y)*x+3*x^2) ∧
    ¬∃ a b c d : ℤ, ∀ x y, g x y=h (a*x+b*y) (c*x+d*y) := by
  refine ⟨lat,sublat,?_,index,by decide,by decide,
    by norm_num [BinaryQuadraticForm.IsGaussReduced,discrim],by decide +kernel,?_,?_⟩
  · intro z Z; obtain ⟨x,y,rfl⟩ := (sublat z).mp Z; apply (lat _).mpr
    exact ⟨x-y,3*y,by apply Zsqrtd.ext <;> dsimp; ring⟩
  · intro x y; dsimp [Zsqrtd.norm_def]; constructor; · ring
    constructor; · ring
    constructor <;> ring
  · rintro ⟨a,b,c,d,E⟩; apply large b d; simpa using (E 0 1).symm

end MetaMathlibExt
