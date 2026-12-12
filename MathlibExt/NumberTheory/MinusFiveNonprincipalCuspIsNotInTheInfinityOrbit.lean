/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Zsqrtd.Basic
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.RingTheory.Ideal.Span
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-! # A cusp outside the orbit of infinity over the integers of the minus-five field -/

namespace MetaMathlibExt
open Matrix Ideal

private lemma criterion {R : Type*} [CommRing R] [IsDomain R] (x y : R) (ne : x ≠ 0 ∨ y ≠ 0) :
    (span ({x,y}:Set R)).IsPrincipal ↔
      ∃ M : SpecialLinearGroup (Fin 2) R, x*M 1 0=y*M 0 0 := by
  constructor
  · rintro ⟨z,Z⟩
    change span ({x,y}:Set R)=span {z} at Z
    have X : x∈span ({z}:Set R) := by rw [← Z]; exact subset_span (by simp)
    have Y : y∈span ({z}:Set R) := by rw [← Z]; exact subset_span (by simp)
    obtain ⟨a,ha⟩ := mem_span_singleton.mp X; obtain ⟨c,hc⟩ := mem_span_singleton.mp Y
    have zn : z≠0 := by rintro rfl; simp_all
    have mem : z∈span ({x,y}:Set R) := by rw [Z]; exact subset_span (by simp)
    obtain ⟨r,s,E⟩ := mem_span_pair.mp mem
    have det : r*a+s*c=1 := by
      apply mul_left_cancel₀ zn; rw [ha,hc] at E; linear_combination E
    let M : Matrix (Fin 2) (Fin 2) R := !![a,-s; c,r]
    have D : M.det=1 := by rw [Matrix.det_fin_two]; change a*r-(-s)*c=1; linear_combination det
    exact ⟨⟨M,D⟩,by change x*c=y*a; rw [ha,hc]; ring⟩
  · rintro ⟨M,E⟩
    have D := M.det_coe; rw [Matrix.det_fin_two] at D
    change M 0 0*M 1 1-M 0 1*M 1 0=1 at D
    let z := x*M 1 1-y*M 0 1
    have xeq : z*M 0 0=x := by dsimp [z]; linear_combination x*D+M 0 1*E
    have yeq : z*M 1 0=y := by dsimp [z]; linear_combination y*D+M 1 1*E
    refine ⟨z,le_antisymm (span_le.mpr ?_) (span_le.mpr ?_)⟩
    · rintro _ (rfl|h)
      · exact mem_span_singleton.mpr ⟨_,xeq.symm⟩
      · obtain rfl := Set.mem_singleton_iff.mp h; exact mem_span_singleton.mpr ⟨_,yeq.symm⟩
    · rintro _ ⟨⟩; apply mem_span_pair.mpr; exact ⟨M 1 1,-M 0 1,by dsimp [z]; ring⟩

private abbrev O := Zsqrtd (-5)
private abbrev s : O := ⟨0,1⟩
local instance mfncinitioInst1 : IsDomain O := by
  let _ : NoZeroDivisors O := ⟨fun {a b} h ↦ by
    have Z := congrArg Zsqrtd.norm h
    rw [Zsqrtd.norm_mul] at Z
    change a.norm*b.norm=0 at Z
    have ns (n : ℤ) : (-5:ℤ)≠n*n := by nlinarith [sq_nonneg n]
    exact (mul_eq_zero.mp Z).imp ((Zsqrtd.norm_eq_zero ns a).mp) ((Zsqrtd.norm_eq_zero ns b).mp)⟩
  exact NoZeroDivisors.to_isDomain _
private lemma nonprincipal : ¬(span ({2,1+s}:Set O)).IsPrincipal := by
  rintro ⟨z,Z⟩; change span ({2,1+s}:Set O)=span {z} at Z
  let e : O →+* ZMod 2 := Zsqrtd.lift ⟨1,by decide⟩
  have proper : span ({2,1+s}:Set O) ≤ RingHom.ker e := by
    apply span_le.mpr; rintro _ (rfl|h)
    · change e 2=0; rw [map_ofNat]; decide
    · obtain rfl := Set.mem_singleton_iff.mp h; change e (1+s)=0; rw [map_add,map_one]
      change (1:ZMod 2)+(0+1*1)=0; decide
  have notunit : ¬IsUnit z := by
    intro U; have T : span ({2,1+s}:Set O)=⊤ := Z.trans (span_singleton_eq_top.mpr U)
    rw [T] at proper; have B := proper (show (1:O)∈(⊤:Ideal O) from trivial)
    exact one_ne_zero ((map_one e).symm.trans B)
  have dx : z∣(2:O) := mem_span_singleton.mp (by rw [← Z]; exact subset_span (by simp))
  have dy : z∣1+s := mem_span_singleton.mp (by rw [← Z]; exact subset_span (by simp))
  obtain ⟨a,A⟩ := dx; obtain ⟨b,B⟩ := dy
  have D : z.norm∣(4:ℤ) := ⟨a.norm,by change (2:O).norm=_; rw [A,Zsqrtd.norm_mul]⟩
  have E : z.norm∣(6:ℤ) := ⟨b.norm,by change (1+s).norm=_; rw [B,Zsqrtd.norm_mul]⟩
  have V : z.norm∣(2:ℤ) := by simpa using dvd_sub E D
  have N := Zsqrtd.norm_nonneg (by decide : (-5:ℤ)≤0) z
  have L := Int.le_of_dvd (by decide : (0:ℤ)<2) V
  have U : z.norm≠1 := by intro Q; exact notunit (Zsqrtd.norm_eq_one_iff.mp (by simp [Q]))
  have nz : z.norm≠0 := by rintro H; rw [H] at V; norm_num at V
  have NN : z.norm=2 := by omega
  change z.re*z.re-(-5)*z.im*z.im=2 at NN
  by_cases h : z.im=0
  · rw [h] at NN; have b : -1≤z.re ∧ z.re≤1 := by constructor <;> nlinarith
    obtain ⟨L,U⟩ := b; generalize z.re=k at NN L U; interval_cases k <;> norm_num at NN
  · have A : 1≤z.im*z.im := by nlinarith [sq_pos_of_ne_zero h]
    nlinarith [sq_nonneg z.re]

/-- **The nonprincipal minus-five cusp cannot be reached from infinity.**
A nonzero integral homogeneous pair $(x,y)$ lies on the same line as the first column of
a determinant-one matrix precisely when its two coordinates generate a principal ideal.
The pair $(2,1+\sqrt{-5})$ fails this condition over the full quadratic ring of integers.

Source: K. Conrad, [*Ideal classes and SL₂*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/SL2classno.pdf),
Example 4.3, p. 5, with the preceding identification of the infinity orbit. -/
public theorem minus_five_nonprincipal_cusp_is_not_in_the_infinity_orbit :
    (∀ x y : Zsqrtd (-5), (x ≠ 0 ∨ y ≠ 0) → ((span ({x,y}:Set (Zsqrtd (-5)))).IsPrincipal ↔
      ∃ M : SpecialLinearGroup (Fin 2) (Zsqrtd (-5)), x*M 1 0=y*M 0 0)) ∧
    ¬∃ M : SpecialLinearGroup (Fin 2) (Zsqrtd (-5)),
      2*M 1 0=(1+Zsqrtd.sqrtd)*M 0 0 := by
  refine ⟨fun x y h ↦ criterion x y h,?_⟩
  exact fun E ↦ nonprincipal ((criterion (2:O) (1+s) (Or.inl (by decide))).mpr E)

end MetaMathlibExt
