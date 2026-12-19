/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace MetaMathlibExt
namespace LenstraQuintic
open Polynomial Matrix Finset
public noncomputable def f : ℤ[X] := X^5-X^3+X^2-X-1
public abbrev R := AdjoinRoot f
public noncomputable def g : R := AdjoinRoot.root f
public abbrev J := Fin 5
public abbrev V := J → ℤ
private lemma mon : f.Monic := by unfold f; monicity <;> norm_num
private lemma deg : f.natDegree=5 := by unfold f; compute_degree <;> norm_num
private noncomputable def B : Module.Basis J ℤ R := (AdjoinRoot.powerBasis'
    mon).basis.reindex (finCongr deg)
private lemma basisEntry (i : J) : B i=g^i.val := by
  rw [B,Module.Basis.reindex_apply,PowerBasis.basis_eq_pow]; rfl
public noncomputable def elem : V ≃ₗ[ℤ] R := B.equivFun.symm
private lemma expr (a : V) : elem a = (a 0 : R) + (a 1 : R)*g + (a 2 : R)*g^2 +
    (a 3 : R)*g^3 + (a 4 : R)*g^4 := by
  rw [elem,Module.Basis.equivFun_symm_apply]; simp [basisEntry,Fin.sum_univ_succ,zsmul_eq_mul]; ring
private def timesG (a : V) : V := ![a 4,a 0+a 4,a 1-a 4,a 2+a 4,a 3]
private lemma shift (a : V) : elem (timesG a) = elem a*g := by
  have rel : g^5 - g^3 + g^2 - g - 1=0 := by
    have z := AdjoinRoot.mk_self (f := f)
    change AdjoinRoot.mk f (X^5-X^3+X^2-X-1) = 0 at z
    simpa only [map_sub,map_add,map_pow,map_one,g,AdjoinRoot.mk_X] using z
  rw [expr,expr]; simp [timesG]; linear_combination -(a 4 : R)*rel
private def T (a : V) : Matrix J J ℤ := fun i j => (timesG^[j.val] a) i
private lemma matrixEq (a : V) : Algebra.leftMulMatrix B (elem a) = T a := by
  have w (n : ℕ) : elem (timesG^[n] a)=elem a*g^n := by
    induction n with
    | zero => simp
    | succ n h => rw [Function.iterate_succ_apply',shift,h,pow_succ]; ring
  ext i j; rw [Algebra.leftMulMatrix_eq_repr_mul,basisEntry,←w]
  exact congrFun (B.equivFun.apply_symm_apply _) _
private lemma unit (a : V) : IsUnit (elem a) ↔ IsUnit (T a).det := by
  rw [←matrixEq, ←Matrix.isUnit_iff_isUnit_det]; constructor
  · intro h; exact h.map (Algebra.leftMulMatrix B)
  · intro h
    obtain ⟨v,hv⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr h (B.equivFun 1)
    let y := elem v
    have h1 : B.equivFun y = v := B.equivFun.apply_symm_apply v
    have eq : elem a*y=1 := B.equivFun.injective (by
      rw [←hv,←h1]; exact (Algebra.leftMulMatrix_mulVec_repr B _ _).symm)
    exact isUnit_iff_exists.mpr ⟨y,eq,(mul_comm ..).trans eq⟩
private def term0 (b c d e : ℤ) : ℤ :=
    (((e * (e * (e * (e * (e))))) + d * ((e * (e * (e * (-e)))) + d * ((e * (e * (-e))) + d *
      ((e * (-e)) + d * (d))))) + c * (((e * (e * (e * (e * (3))))) + d * ((e * (e * (e *
      (4)))) + d * ((e * (e)) + d * ((e * (-5)) + -d)))) + c * (((e * (e * (-e))) + d * ((e *
      (e * (6))) + d * ((e * (4)) + -d))) + c * (((e * (-e)) + d * ((e * (3)) + -d)) + c * ((e
      * (2)) + c))))) + b * ((((e * (e * (e * (e * (-7))))) + d * ((e * (e * (e * (-4)))) + d
      * ((e * (e * (2))) + d * ((e) + d * (3))))) + c * (((e * (e * (e * (-5)))) + d * ((e *
      (e * (-11))) + d * ((e * (-10)) + d * (4)))) + c * (((e * (e * (-2))) + d * ((e * (-9))
      + d)) + c * (((e * (-2)) + d * (-5)) + -c)))) + b * ((((e * (e * (e * (8)))) + d * ((e *
      (e * (12))) + d * ((e * (-4)) + -d))) + c * (((e * (e * (11))) + d * ((e) + d * (6))) +
      c * (((e * (3)) + d * (4)) + -c))) + b * ((((e * (-e)) + d * ((e * (-6)) + -d)) + c *
      (((e * (-6)) + d * (3)) + -c)) + b * (((e * (-3)) + d * (2)) + b))))
private def term1 (b c d e : ℤ) : ℤ :=
    (((e * (e * (e * (e * (11))))) + d * ((e * (e * (e * (5)))) + d * ((e * (e * (6))) + d *
      ((e * (-3)) + d * (-7))))) + c * ((d * ((e * (e * (11))) + d * ((e * (24)) + d * (-4))))
      + c * (((e * (e * (-11))) + d * ((e * (11)) + d * (2))) + c * (((e) + d) + c * (3))))) +
      b * ((((e * (e * (e * (-20)))) + d * ((e * (e * (-15))) + d * ((e * (6)) + d * (-5)))) +
      c * (((e * (e * (-9))) + d * ((-e) + d * (-11))) + c * (((e * (11)) + d * (-10)) + c *
      (4)))) + b * ((((e * (e * (7))) + d * ((e * (14)) + d * (-2))) + c * (((e * (15)) + d *
      (-9)) + c)) + b * ((((e) + d * (-2)) + c * (-5)) + -b)))
private def term2 (b c d e : ℤ) : ℤ :=
    (((e * (e * (e * (11)))) + d * ((e * (e * (-13))) + d * ((e * (5)) + d * (8)))) + c * (((e
      * (e * (-12))) + d * ((e * (-13)) + d * (12))) + c * (((e * (-14)) + d * (-4)) + -c))) +
      b * ((((e * (e * (-12))) + d * ((e * (-8)) + d * (11))) + c * (((e * (4)) + d) + c *
      (6))) + b * ((((e * (5)) + d * (3)) + c * (4)) + -b))
private def term3 (b c d e : ℤ) : ℤ :=
    (((e*(e*(11)))+d*((e*(-11))+-d))+c*(((e)+d*(-6))+-c))+b*(((d*(-6))+c*(3))+-b)
private def term4 (_b c d e : ℤ) : ℤ := ((e*(6))+d*(-3))+c*(2)
private def term5 (_b _c _d _e : ℤ) : ℤ := 1
private def detVal (a : V) : ℤ :=
  a 0^0*term0 (a 1) (a 2) (a 3) (a 4) + a 0^1*term1 (a 1) (a 2) (a 3) (a 4) + a 0^2*term2
    (a 1) (a 2) (a 3) (a 4) + a 0^3*term3 (a 1) (a 2) (a 3) (a 4) + a 0^4*term4 (a 1) (a 2)
      (a 3) (a 4) + a 0^5*term5 (a 1) (a 2) (a 3) (a 4)
set_option maxRecDepth 50000 in
-- The five cofactors expand recursively into the quintic norm form.
set_option maxHeartbeats 4000000 in
-- Expanding this five-dimensional determinant compares its 120 signed products.
private lemma det_eq (a : V) : (T a).det = detVal a := by
  simp [Matrix.det_succ_row_zero,Fin.sum_univ_succ, Fin.succAbove,
    T,timesG,Function.iterate_succ_apply',detVal,term0,term1,term2,term3,term4,term5]; ring
private def test (a : V) := (detVal a).natAbs == 1
private lemma isUnit_iff (a : V) : IsUnit (elem a) ↔ test a = true := by
  rw [unit,det_eq,Int.isUnit_iff]; simp [test,Int.natAbs_eq_iff]
private instance primeFive : Fact (Nat.Prime 5) := ⟨by decide⟩
private noncomputable def reduce : R →+* ZMod 5 := AdjoinRoot.lift (Int.castRingHom _) 2
    (by norm_num [f]; decide)
private def val5 (a : V) := ((a 0 : ZMod 5) + 2*a 1+4*a 2+8*a 3+16*a 4 : ZMod 5)
private lemma mod5 (a : V) : reduce (elem a) = val5 a := by rw [expr]; simp [reduce,g,val5]; ring
public def compatible (x y : R) := IsUnit (x-y)
public def pairwiseUnits (S : Finset R) := ∀ x ∈ S, ∀ y ∈ S, x≠y → compatible x y
private lemma atMost (S : Finset R) (h : pairwiseUnits S) : S.card ≤ 5 := by
  classical
  have inj : Set.InjOn reduce S := by
    intro a ha b hb e; by_contra ne
    have u := (h a ha b hb ne).map reduce
    rw [map_sub,e,sub_self] at u; exact not_isUnit_zero u
  exact (Finset.card_le_card_of_injOn (t := (univ : Finset (ZMod 5))) reduce
    (fun _ _ => mem_univ _) inj).trans_eq (by simp)
public abbrev Idx := Fin 3125
public def coords (i : Idx) (j : J) : ℤ := ((i.val/5^j.val%5 : ℕ) : ℤ)-2
public def inside (v : V) := ∀ j, |v j|≤2
private def code (a : V) := (a 0+2).toNat + 5*(a 1+2).toNat + 25*(a 2+2).toNat + 125*(a
    3+2).toNat + 625*(a 4+2).toNat
private lemma covered (a : V) : inside a ↔ ∃ i : Idx, coords i=a := by
  constructor
  · intro h; have z (j : J) := abs_le.mp (h j)
    have bd : code a < 3125 := by
      unfold code; have := z 0; have := z 1; have := z 2; have := z 3; have := z 4; omega
    refine ⟨⟨code a,bd⟩,?_⟩; funext j; have h0 := z 0; have h1 := z 1; have h2 := z 2
    have h3 := z 3; have h4 := z 4
    fin_cases j <;> simp [coords,code] <;> omega
  · rintro ⟨i,rfl⟩ j; unfold coords; apply abs_le.mpr
    have := Nat.mod_lt (i.val/5^j.val) (by decide : 0<5); omega
set_option maxRecDepth 16000 in
-- Reconstruct all 3125 elements from their five bounded coefficients.
private lemma inj : Function.Injective coords := by
  intro i j h; have eq := congrArg code h
  have inv := (by decide +kernel : ∀ k : Idx, code (coords k)=k.val)
  exact Fin.ext ((inv i).symm.trans (eq.trans (inv j)))
private def vOne : V := ![1,0,0,0,0]
private def vRoot : V := ![0,1,0,0,0]
public def extendsTriple (x : R) := compatible x 0 ∧ compatible x 1 ∧ compatible x g
private def isExt (a : V) := test a && test (a-vOne) && test (a-vRoot)
private lemma ext_iff (a : V) : extendsTriple (elem a) ↔ isExt a = true := by
  have e1 : elem vOne=1 := by simp [expr,vOne]
  have eg : elem vRoot=g := by simp [expr,vRoot]
  unfold extendsTriple compatible isExt
  simp only [sub_zero,←e1,←eg,←map_sub,isUnit_iff,Bool.and_eq_true]; tauto
private def chosen : Finset Idx := {807, 933, 959, 963, 1063, 1424, 1442, 1467, 1542, 1543,
    1568, 1583, 1586, 1587, 1688, 1706, 2066, 2166, 2167, 2170, 2192, 2282, 2323, 2348, 2586}
private def checkIdx (n : ℕ) :=
  let i := Fin.ofNat 3125 n
  isExt (coords i) = decide (i ∈ chosen)
private instance chDec (n : ℕ) : Decidable (checkIdx n) := by unfold checkIdx; infer_instance
private lemma indivAt0 : ∀ u : Fin 40, checkIdx (0 + u.val) := by decide +kernel
private lemma indivAt40 : ∀ u : Fin 40, checkIdx (40 + u.val) := by decide +kernel
private lemma indivAt80 : ∀ u : Fin 40, checkIdx (80 + u.val) := by decide +kernel
private lemma indivAt120 : ∀ u : Fin 40, checkIdx (120 + u.val) := by decide +kernel
private lemma indivAt160 : ∀ u : Fin 40, checkIdx (160 + u.val) := by decide +kernel
private lemma indivAt200 : ∀ u : Fin 40, checkIdx (200 + u.val) := by decide +kernel
private lemma indivAt240 : ∀ u : Fin 40, checkIdx (240 + u.val) := by decide +kernel
private lemma indivAt280 : ∀ u : Fin 40, checkIdx (280 + u.val) := by decide +kernel
private lemma indivAt320 : ∀ u : Fin 40, checkIdx (320 + u.val) := by decide +kernel
private lemma indivAt360 : ∀ u : Fin 40, checkIdx (360 + u.val) := by decide +kernel
private lemma indivAt400 : ∀ u : Fin 40, checkIdx (400 + u.val) := by decide +kernel
private lemma indivAt440 : ∀ u : Fin 40, checkIdx (440 + u.val) := by decide +kernel
private lemma indivAt480 : ∀ u : Fin 40, checkIdx (480 + u.val) := by decide +kernel
private lemma indivAt520 : ∀ u : Fin 40, checkIdx (520 + u.val) := by decide +kernel
private lemma indivAt560 : ∀ u : Fin 40, checkIdx (560 + u.val) := by decide +kernel
private lemma indivAt600 : ∀ u : Fin 40, checkIdx (600 + u.val) := by decide +kernel
private lemma indivAt640 : ∀ u : Fin 40, checkIdx (640 + u.val) := by decide +kernel
private lemma indivAt680 : ∀ u : Fin 40, checkIdx (680 + u.val) := by decide +kernel
private lemma indivAt720 : ∀ u : Fin 40, checkIdx (720 + u.val) := by decide +kernel
private lemma indivAt760 : ∀ u : Fin 40, checkIdx (760 + u.val) := by decide +kernel
private lemma indivAt800 : ∀ u : Fin 40, checkIdx (800 + u.val) := by decide +kernel
private lemma indivAt840 : ∀ u : Fin 40, checkIdx (840 + u.val) := by decide +kernel
private lemma indivAt880 : ∀ u : Fin 40, checkIdx (880 + u.val) := by decide +kernel
private lemma indivAt920 : ∀ u : Fin 40, checkIdx (920 + u.val) := by decide +kernel
private lemma indivAt960 : ∀ u : Fin 40, checkIdx (960 + u.val) := by decide +kernel
private lemma indivAt1000 : ∀ u : Fin 40, checkIdx (1000 + u.val) := by decide +kernel
private lemma indivAt1040 : ∀ u : Fin 40, checkIdx (1040 + u.val) := by decide +kernel
private lemma indivAt1080 : ∀ u : Fin 40, checkIdx (1080 + u.val) := by decide +kernel
private lemma indivAt1120 : ∀ u : Fin 40, checkIdx (1120 + u.val) := by decide +kernel
private lemma indivAt1160 : ∀ u : Fin 40, checkIdx (1160 + u.val) := by decide +kernel
private lemma indivAt1200 : ∀ u : Fin 40, checkIdx (1200 + u.val) := by decide +kernel
private lemma indivAt1240 : ∀ u : Fin 40, checkIdx (1240 + u.val) := by decide +kernel
private lemma indivAt1280 : ∀ u : Fin 40, checkIdx (1280 + u.val) := by decide +kernel
private lemma indivAt1320 : ∀ u : Fin 40, checkIdx (1320 + u.val) := by decide +kernel
private lemma indivAt1360 : ∀ u : Fin 40, checkIdx (1360 + u.val) := by decide +kernel
private lemma indivAt1400 : ∀ u : Fin 40, checkIdx (1400 + u.val) := by decide +kernel
private lemma indivAt1440 : ∀ u : Fin 40, checkIdx (1440 + u.val) := by decide +kernel
private lemma indivAt1480 : ∀ u : Fin 40, checkIdx (1480 + u.val) := by decide +kernel
private lemma indivAt1520 : ∀ u : Fin 40, checkIdx (1520 + u.val) := by decide +kernel
private lemma indivAt1560 : ∀ u : Fin 40, checkIdx (1560 + u.val) := by decide +kernel
private lemma indivAt1600 : ∀ u : Fin 40, checkIdx (1600 + u.val) := by decide +kernel
private lemma indivAt1640 : ∀ u : Fin 40, checkIdx (1640 + u.val) := by decide +kernel
private lemma indivAt1680 : ∀ u : Fin 40, checkIdx (1680 + u.val) := by decide +kernel
private lemma indivAt1720 : ∀ u : Fin 40, checkIdx (1720 + u.val) := by decide +kernel
private lemma indivAt1760 : ∀ u : Fin 40, checkIdx (1760 + u.val) := by decide +kernel
private lemma indivAt1800 : ∀ u : Fin 40, checkIdx (1800 + u.val) := by decide +kernel
private lemma indivAt1840 : ∀ u : Fin 40, checkIdx (1840 + u.val) := by decide +kernel
private lemma indivAt1880 : ∀ u : Fin 40, checkIdx (1880 + u.val) := by decide +kernel
private lemma indivAt1920 : ∀ u : Fin 40, checkIdx (1920 + u.val) := by decide +kernel
private lemma indivAt1960 : ∀ u : Fin 40, checkIdx (1960 + u.val) := by decide +kernel
private lemma indivAt2000 : ∀ u : Fin 40, checkIdx (2000 + u.val) := by decide +kernel
private lemma indivAt2040 : ∀ u : Fin 40, checkIdx (2040 + u.val) := by decide +kernel
private lemma indivAt2080 : ∀ u : Fin 40, checkIdx (2080 + u.val) := by decide +kernel
private lemma indivAt2120 : ∀ u : Fin 40, checkIdx (2120 + u.val) := by decide +kernel
private lemma indivAt2160 : ∀ u : Fin 40, checkIdx (2160 + u.val) := by decide +kernel
private lemma indivAt2200 : ∀ u : Fin 40, checkIdx (2200 + u.val) := by decide +kernel
private lemma indivAt2240 : ∀ u : Fin 40, checkIdx (2240 + u.val) := by decide +kernel
private lemma indivAt2280 : ∀ u : Fin 40, checkIdx (2280 + u.val) := by decide +kernel
private lemma indivAt2320 : ∀ u : Fin 40, checkIdx (2320 + u.val) := by decide +kernel
private lemma indivAt2360 : ∀ u : Fin 40, checkIdx (2360 + u.val) := by decide +kernel
private lemma indivAt2400 : ∀ u : Fin 40, checkIdx (2400 + u.val) := by decide +kernel
private lemma indivAt2440 : ∀ u : Fin 40, checkIdx (2440 + u.val) := by decide +kernel
private lemma indivAt2480 : ∀ u : Fin 40, checkIdx (2480 + u.val) := by decide +kernel
private lemma indivAt2520 : ∀ u : Fin 40, checkIdx (2520 + u.val) := by decide +kernel
private lemma indivAt2560 : ∀ u : Fin 40, checkIdx (2560 + u.val) := by decide +kernel
private lemma indivAt2600 : ∀ u : Fin 40, checkIdx (2600 + u.val) := by decide +kernel
private lemma indivAt2640 : ∀ u : Fin 40, checkIdx (2640 + u.val) := by decide +kernel
private lemma indivAt2680 : ∀ u : Fin 40, checkIdx (2680 + u.val) := by decide +kernel
private lemma indivAt2720 : ∀ u : Fin 40, checkIdx (2720 + u.val) := by decide +kernel
private lemma indivAt2760 : ∀ u : Fin 40, checkIdx (2760 + u.val) := by decide +kernel
private lemma indivAt2800 : ∀ u : Fin 40, checkIdx (2800 + u.val) := by decide +kernel
private lemma indivAt2840 : ∀ u : Fin 40, checkIdx (2840 + u.val) := by decide +kernel
private lemma indivAt2880 : ∀ u : Fin 40, checkIdx (2880 + u.val) := by decide +kernel
private lemma indivAt2920 : ∀ u : Fin 40, checkIdx (2920 + u.val) := by decide +kernel
private lemma indivAt2960 : ∀ u : Fin 40, checkIdx (2960 + u.val) := by decide +kernel
private lemma indivAt3000 : ∀ u : Fin 40, checkIdx (3000 + u.val) := by decide +kernel
private lemma indivAt3040 : ∀ u : Fin 40, checkIdx (3040 + u.val) := by decide +kernel
private lemma indivAt3080 : ∀ u : Fin 40, checkIdx (3080 + u.val) := by decide +kernel
private lemma indivAt3120 : ∀ u : Fin 5, checkIdx (3120 + u.val) := by decide +kernel
private lemma indivFrom0 (n : ℕ) (lo : 0 ≤ n) (hi : n < 480) : checkIdx n := by
  by_cases h0 : n < 40
  · exact (show 0 + (n-0) = n by omega) ▸ indivAt0 ⟨n - 0, by omega⟩
  by_cases h40 : n < 80
  · exact (show 40 + (n-40) = n by omega) ▸ indivAt40 ⟨n - 40, by omega⟩
  by_cases h80 : n < 120
  · exact (show 80 + (n-80) = n by omega) ▸ indivAt80 ⟨n - 80, by omega⟩
  by_cases h120 : n < 160
  · exact (show 120 + (n-120) = n by omega) ▸ indivAt120 ⟨n - 120, by omega⟩
  by_cases h160 : n < 200
  · exact (show 160 + (n-160) = n by omega) ▸ indivAt160 ⟨n - 160, by omega⟩
  by_cases h200 : n < 240
  · exact (show 200 + (n-200) = n by omega) ▸ indivAt200 ⟨n - 200, by omega⟩
  by_cases h240 : n < 280
  · exact (show 240 + (n-240) = n by omega) ▸ indivAt240 ⟨n - 240, by omega⟩
  by_cases h280 : n < 320
  · exact (show 280 + (n-280) = n by omega) ▸ indivAt280 ⟨n - 280, by omega⟩
  by_cases h320 : n < 360
  · exact (show 320 + (n-320) = n by omega) ▸ indivAt320 ⟨n - 320, by omega⟩
  by_cases h360 : n < 400
  · exact (show 360 + (n-360) = n by omega) ▸ indivAt360 ⟨n - 360, by omega⟩
  by_cases h400 : n < 440
  · exact (show 400 + (n-400) = n by omega) ▸ indivAt400 ⟨n - 400, by omega⟩
  exact (show 440 + (n-440) = n by omega) ▸ indivAt440 ⟨n - 440, by omega⟩
private lemma indivFrom480 (n : ℕ) (lo : 480 ≤ n) (hi : n < 960) : checkIdx n := by
  by_cases h480 : n < 520
  · exact (show 480 + (n-480) = n by omega) ▸ indivAt480 ⟨n - 480, by omega⟩
  by_cases h520 : n < 560
  · exact (show 520 + (n-520) = n by omega) ▸ indivAt520 ⟨n - 520, by omega⟩
  by_cases h560 : n < 600
  · exact (show 560 + (n-560) = n by omega) ▸ indivAt560 ⟨n - 560, by omega⟩
  by_cases h600 : n < 640
  · exact (show 600 + (n-600) = n by omega) ▸ indivAt600 ⟨n - 600, by omega⟩
  by_cases h640 : n < 680
  · exact (show 640 + (n-640) = n by omega) ▸ indivAt640 ⟨n - 640, by omega⟩
  by_cases h680 : n < 720
  · exact (show 680 + (n-680) = n by omega) ▸ indivAt680 ⟨n - 680, by omega⟩
  by_cases h720 : n < 760
  · exact (show 720 + (n-720) = n by omega) ▸ indivAt720 ⟨n - 720, by omega⟩
  by_cases h760 : n < 800
  · exact (show 760 + (n-760) = n by omega) ▸ indivAt760 ⟨n - 760, by omega⟩
  by_cases h800 : n < 840
  · exact (show 800 + (n-800) = n by omega) ▸ indivAt800 ⟨n - 800, by omega⟩
  by_cases h840 : n < 880
  · exact (show 840 + (n-840) = n by omega) ▸ indivAt840 ⟨n - 840, by omega⟩
  by_cases h880 : n < 920
  · exact (show 880 + (n-880) = n by omega) ▸ indivAt880 ⟨n - 880, by omega⟩
  exact (show 920 + (n-920) = n by omega) ▸ indivAt920 ⟨n - 920, by omega⟩
private lemma indivFrom960 (n : ℕ) (lo : 960 ≤ n) (hi : n < 1440) : checkIdx n := by
  by_cases h960 : n < 1000
  · exact (show 960 + (n-960) = n by omega) ▸ indivAt960 ⟨n - 960, by omega⟩
  by_cases h1000 : n < 1040
  · exact (show 1000 + (n-1000) = n by omega) ▸ indivAt1000 ⟨n - 1000, by omega⟩
  by_cases h1040 : n < 1080
  · exact (show 1040 + (n-1040) = n by omega) ▸ indivAt1040 ⟨n - 1040, by omega⟩
  by_cases h1080 : n < 1120
  · exact (show 1080 + (n-1080) = n by omega) ▸ indivAt1080 ⟨n - 1080, by omega⟩
  by_cases h1120 : n < 1160
  · exact (show 1120 + (n-1120) = n by omega) ▸ indivAt1120 ⟨n - 1120, by omega⟩
  by_cases h1160 : n < 1200
  · exact (show 1160 + (n-1160) = n by omega) ▸ indivAt1160 ⟨n - 1160, by omega⟩
  by_cases h1200 : n < 1240
  · exact (show 1200 + (n-1200) = n by omega) ▸ indivAt1200 ⟨n - 1200, by omega⟩
  by_cases h1240 : n < 1280
  · exact (show 1240 + (n-1240) = n by omega) ▸ indivAt1240 ⟨n - 1240, by omega⟩
  by_cases h1280 : n < 1320
  · exact (show 1280 + (n-1280) = n by omega) ▸ indivAt1280 ⟨n - 1280, by omega⟩
  by_cases h1320 : n < 1360
  · exact (show 1320 + (n-1320) = n by omega) ▸ indivAt1320 ⟨n - 1320, by omega⟩
  by_cases h1360 : n < 1400
  · exact (show 1360 + (n-1360) = n by omega) ▸ indivAt1360 ⟨n - 1360, by omega⟩
  exact (show 1400 + (n-1400) = n by omega) ▸ indivAt1400 ⟨n - 1400, by omega⟩
private lemma indivFrom1440 (n : ℕ) (lo : 1440 ≤ n) (hi : n < 1920) : checkIdx n := by
  by_cases h1440 : n < 1480
  · exact (show 1440 + (n-1440) = n by omega) ▸ indivAt1440 ⟨n - 1440, by omega⟩
  by_cases h1480 : n < 1520
  · exact (show 1480 + (n-1480) = n by omega) ▸ indivAt1480 ⟨n - 1480, by omega⟩
  by_cases h1520 : n < 1560
  · exact (show 1520 + (n-1520) = n by omega) ▸ indivAt1520 ⟨n - 1520, by omega⟩
  by_cases h1560 : n < 1600
  · exact (show 1560 + (n-1560) = n by omega) ▸ indivAt1560 ⟨n - 1560, by omega⟩
  by_cases h1600 : n < 1640
  · exact (show 1600 + (n-1600) = n by omega) ▸ indivAt1600 ⟨n - 1600, by omega⟩
  by_cases h1640 : n < 1680
  · exact (show 1640 + (n-1640) = n by omega) ▸ indivAt1640 ⟨n - 1640, by omega⟩
  by_cases h1680 : n < 1720
  · exact (show 1680 + (n-1680) = n by omega) ▸ indivAt1680 ⟨n - 1680, by omega⟩
  by_cases h1720 : n < 1760
  · exact (show 1720 + (n-1720) = n by omega) ▸ indivAt1720 ⟨n - 1720, by omega⟩
  by_cases h1760 : n < 1800
  · exact (show 1760 + (n-1760) = n by omega) ▸ indivAt1760 ⟨n - 1760, by omega⟩
  by_cases h1800 : n < 1840
  · exact (show 1800 + (n-1800) = n by omega) ▸ indivAt1800 ⟨n - 1800, by omega⟩
  by_cases h1840 : n < 1880
  · exact (show 1840 + (n-1840) = n by omega) ▸ indivAt1840 ⟨n - 1840, by omega⟩
  exact (show 1880 + (n-1880) = n by omega) ▸ indivAt1880 ⟨n - 1880, by omega⟩
private lemma indivFrom1920 (n : ℕ) (lo : 1920 ≤ n) (hi : n < 2400) : checkIdx n := by
  by_cases h1920 : n < 1960
  · exact (show 1920 + (n-1920) = n by omega) ▸ indivAt1920 ⟨n - 1920, by omega⟩
  by_cases h1960 : n < 2000
  · exact (show 1960 + (n-1960) = n by omega) ▸ indivAt1960 ⟨n - 1960, by omega⟩
  by_cases h2000 : n < 2040
  · exact (show 2000 + (n-2000) = n by omega) ▸ indivAt2000 ⟨n - 2000, by omega⟩
  by_cases h2040 : n < 2080
  · exact (show 2040 + (n-2040) = n by omega) ▸ indivAt2040 ⟨n - 2040, by omega⟩
  by_cases h2080 : n < 2120
  · exact (show 2080 + (n-2080) = n by omega) ▸ indivAt2080 ⟨n - 2080, by omega⟩
  by_cases h2120 : n < 2160
  · exact (show 2120 + (n-2120) = n by omega) ▸ indivAt2120 ⟨n - 2120, by omega⟩
  by_cases h2160 : n < 2200
  · exact (show 2160 + (n-2160) = n by omega) ▸ indivAt2160 ⟨n - 2160, by omega⟩
  by_cases h2200 : n < 2240
  · exact (show 2200 + (n-2200) = n by omega) ▸ indivAt2200 ⟨n - 2200, by omega⟩
  by_cases h2240 : n < 2280
  · exact (show 2240 + (n-2240) = n by omega) ▸ indivAt2240 ⟨n - 2240, by omega⟩
  by_cases h2280 : n < 2320
  · exact (show 2280 + (n-2280) = n by omega) ▸ indivAt2280 ⟨n - 2280, by omega⟩
  by_cases h2320 : n < 2360
  · exact (show 2320 + (n-2320) = n by omega) ▸ indivAt2320 ⟨n - 2320, by omega⟩
  exact (show 2360 + (n-2360) = n by omega) ▸ indivAt2360 ⟨n - 2360, by omega⟩
private lemma indivFrom2400 (n : ℕ) (lo : 2400 ≤ n) (hi : n < 2880) : checkIdx n := by
  by_cases h2400 : n < 2440
  · exact (show 2400 + (n-2400) = n by omega) ▸ indivAt2400 ⟨n - 2400, by omega⟩
  by_cases h2440 : n < 2480
  · exact (show 2440 + (n-2440) = n by omega) ▸ indivAt2440 ⟨n - 2440, by omega⟩
  by_cases h2480 : n < 2520
  · exact (show 2480 + (n-2480) = n by omega) ▸ indivAt2480 ⟨n - 2480, by omega⟩
  by_cases h2520 : n < 2560
  · exact (show 2520 + (n-2520) = n by omega) ▸ indivAt2520 ⟨n - 2520, by omega⟩
  by_cases h2560 : n < 2600
  · exact (show 2560 + (n-2560) = n by omega) ▸ indivAt2560 ⟨n - 2560, by omega⟩
  by_cases h2600 : n < 2640
  · exact (show 2600 + (n-2600) = n by omega) ▸ indivAt2600 ⟨n - 2600, by omega⟩
  by_cases h2640 : n < 2680
  · exact (show 2640 + (n-2640) = n by omega) ▸ indivAt2640 ⟨n - 2640, by omega⟩
  by_cases h2680 : n < 2720
  · exact (show 2680 + (n-2680) = n by omega) ▸ indivAt2680 ⟨n - 2680, by omega⟩
  by_cases h2720 : n < 2760
  · exact (show 2720 + (n-2720) = n by omega) ▸ indivAt2720 ⟨n - 2720, by omega⟩
  by_cases h2760 : n < 2800
  · exact (show 2760 + (n-2760) = n by omega) ▸ indivAt2760 ⟨n - 2760, by omega⟩
  by_cases h2800 : n < 2840
  · exact (show 2800 + (n-2800) = n by omega) ▸ indivAt2800 ⟨n - 2800, by omega⟩
  exact (show 2840 + (n-2840) = n by omega) ▸ indivAt2840 ⟨n - 2840, by omega⟩
private lemma indivFrom2880 (n : ℕ) (lo : 2880 ≤ n) (hi : n < 3125) : checkIdx n := by
  by_cases h2880 : n < 2920
  · exact (show 2880 + (n-2880) = n by omega) ▸ indivAt2880 ⟨n - 2880, by omega⟩
  by_cases h2920 : n < 2960
  · exact (show 2920 + (n-2920) = n by omega) ▸ indivAt2920 ⟨n - 2920, by omega⟩
  by_cases h2960 : n < 3000
  · exact (show 2960 + (n-2960) = n by omega) ▸ indivAt2960 ⟨n - 2960, by omega⟩
  by_cases h3000 : n < 3040
  · exact (show 3000 + (n-3000) = n by omega) ▸ indivAt3000 ⟨n - 3000, by omega⟩
  by_cases h3040 : n < 3080
  · exact (show 3040 + (n-3040) = n by omega) ▸ indivAt3040 ⟨n - 3040, by omega⟩
  by_cases h3080 : n < 3120
  · exact (show 3080 + (n-3080) = n by omega) ▸ indivAt3080 ⟨n - 3080, by omega⟩
  exact (show 3120 + (n-3120) = n by omega) ▸ indivAt3120 ⟨n - 3120, by omega⟩
private lemma indiv (n : ℕ) (lo : 0 ≤ n) (hi : n < 3125) : checkIdx n := by
  by_cases h0 : n < 480
  · exact indivFrom0 n (by omega) (by omega)
  by_cases h480 : n < 960
  · exact indivFrom480 n (by omega) (by omega)
  by_cases h960 : n < 1440
  · exact indivFrom960 n (by omega) (by omega)
  by_cases h1440 : n < 1920
  · exact indivFrom1440 n (by omega) (by omega)
  by_cases h1920 : n < 2400
  · exact indivFrom1920 n (by omega) (by omega)
  by_cases h2400 : n < 2880
  · exact indivFrom2400 n (by omega) (by omega)
  exact indivFrom2880 n (by omega) (by omega)
private lemma available (i : Idx) : extendsTriple (elem (coords i)) ↔ i ∈ chosen := by
  rw [ext_iff]; have h := indiv i.val (by omega) i.isLt
  simpa [checkIdx] using congrArg (· = true) h
public noncomputable def extensions : Finset Idx := by
  classical exact Finset.univ.filter (fun i => extendsTriple (elem (coords i)))
public noncomputable def pairs : Finset (Idx × Idx) := by
  classical exact (extensions ×ˢ extensions).filter (fun q => q.1.val < q.2.val ∧
    compatible (elem (coords q.1)) (elem (coords q.2)))
private lemma eqChosen : extensions=chosen := by classical ext i; simp [extensions,available]
private lemma pairCount : pairs.card=81 := by
  classical
  have e : pairs = (chosen ×ˢ chosen).filter (fun q => q.1.val<q.2.val ∧ test
    (coords q.1 - coords q.2)) := by
    unfold pairs; rw [eqChosen]; apply filter_congr; intro x _
    simp [compatible,←map_sub,isUnit_iff]
  rw [e]; decide +kernel
public noncomputable def residueCount (r : ZMod 5) := (extensions.filter (fun i => reduce
    (elem (coords i))=r)).card
private lemma redC (r : ZMod 5) : residueCount r = (chosen.filter (fun i => val5
    (coords i)=r)).card := by simp [residueCount,eqChosen,mod5]
end LenstraQuintic
open LenstraQuintic

/-- **Height-two unit-difference extensions in Lenstra’s quintic order.**
Let $\gamma$ be the class of $X$ in the quintic order $\mathbb Z[X]/(X^5-X^3+X^2-X-1)$, and say
that $a_0+a_1\gamma+\dots+a_4\gamma^4$ ($a_i\in\mathbb Z$) has height at most two when every
$|a_i|\le2$. Then $\gamma$ and $\gamma-1$ are units, and exactly $25$ elements $x$ of height at
most two make $x$, $x-1$ and $x-\gamma$ all units. The reduction modulo five sending $\gamma$
to $2$ maps $12$ of them to $3$ and $13$ to $4$. Exactly $81$ unordered pairs of these $25$
elements have a unit difference, so extend $0,1,\gamma$ to five elements with all differences
units. No six elements of the order have all their differences units.

Source: H. W. Lenstra, Jr., *Euclidean Number Fields 2*, Math. Intelligencer 2 (1980),
[(11)–(13) and the quintic example, p. 76](https://pub.math.leidenuniv.nl/~lenstrahw/PUBLICATIONS/1980e/art.pdf#page=4).
Lenstra gives the order and one five-element set. The height-two census and the unrestricted
upper bound are derived here. -/
public theorem height_two_unit_difference_extensions_in_lenstras_quintic_order :
    Function.Injective coords ∧ (∀ a : V, inside a ↔ ∃ i : Idx, coords i=a) ∧
    IsUnit g ∧ IsUnit (g-1) ∧ extensions.card=25 ∧ residueCount 3=12 ∧ residueCount 4=13 ∧
    pairs.card=81 ∧ ∀ S : Finset R, pairwiseUnits S → S.card≤5 := by
  have eg : elem vRoot=g := by simp [expr,vRoot]
  have eo : elem vOne=1 := by simp [expr,vOne]
  refine ⟨inj,covered,?_,?_,?_,?_,?_,pairCount,atMost⟩
  · rw [←eg,isUnit_iff]; decide +kernel
  · rw [←eg,←eo,←map_sub,isUnit_iff]; decide +kernel
  · rw [eqChosen]; decide +kernel
  all_goals rw [redC]; decide +kernel
end MetaMathlibExt
