/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.NumberTheory.Multiplicity
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace MetaMathlibExt
namespace TernaryFrobenius
open Matrix
noncomputable section
/-- The coefficient ring at precision k+1. -/
public abbrev R (k : ℕ) := ZMod (3^(k+1))
/-- Two-dimensional matrices. -/
public abbrev Mat (K : Type*) := Matrix (Fin 2) (Fin 2) K
/-- Reduction to the residue field of three elements. -/
@[expose] public def red (k : ℕ) : R k →+* ZMod 3 := ZMod.castHom (dvd_pow_self 3 (by omega)) _
/-- The companion matrix of X²−tX+2. -/
public def C {K : Type*} [Ring K] (t : K) : Mat K := !![0, -2; 1, t]
/-- Matrices of determinant two reducing to the prescribed companion at precision one. -/
@[expose] public def Lifts (k : ℕ) := {A : Mat (R k) // A.det=2 ∧ A.map (red k)=C (1:ZMod 3)}
/-- Conjugacy by an invertible matrix congruent to the identity. -/
public def Strict (k : ℕ) (A B : Mat (R k)) := ∃ S : (Mat (R k))ˣ,
  (S.val).map (red k)=1 ∧ A*S.val=S.val*B
private abbrev F (k j : ℕ) := {x : R k // red k x=(j:ZMod 3)}
private lemma redVal {k : ℕ} (x : R k) : red k x=(x.val:ZMod 3) := by
  rw [←map_natCast (red k) x.val,ZMod.natCast_zmod_val]
private def param (k j : ℕ) (hj : j < 3) : F k j ≃ Fin (3 ^ k) where
  toFun x := ⟨x.val.val/3, by
    have v := ZMod.val_lt x.val
    change _ < 3^(k+1) at v
    have h := pow_succ 3 k
    omega⟩
  invFun i := ⟨((3*i.val+j:ℕ):R k), by
    rw [map_natCast]; push_cast; rw [show (3:ZMod 3)=0 by decide,zero_mul,zero_add]⟩
  left_inv x := by
    apply Subtype.ext; have h := x.prop; rw [redVal,ZMod.natCast_eq_natCast_iff'] at h
    rw [Nat.mod_eq_of_lt hj] at h
    change ((3*(x.val.val/3)+j:ℕ):R k)=x.val
    rw [show 3*(x.val.val/3)+j=x.val.val by omega,ZMod.natCast_zmod_val]
  right_inv i := by
    apply Fin.ext; change (((3*i.val+j:ℕ):R k).val)/3=i.val
    have h : 3*i.val+j<3^(k+1) := by rw [pow_succ]; omega
    rw [ZMod.val_natCast_of_lt h]; omega
private lemma uone {k : ℕ} {x : R k} (hx : red k x = 1) : IsUnit x := by
  rw [redVal] at hx; have nd : ¬3∣x.val := by
    intro dv; have h := (ZMod.natCast_eq_zero_iff _ _).mpr dv; rw [hx] at h; exact one_ne_zero h
  rw [← ZMod.natCast_zmod_val x]; exact (ZMod.isUnit_iff_coprime ..).mpr
    ((Nat.prime_three.coprime_iff_not_dvd.mpr nd).symm.pow_right _)
private lemma entries {k : ℕ} (A : Lifts k) :
    red k (A.val 0 0)=0 ∧ red k (A.val 0 1)=1 ∧ red k (A.val 1 0)=1 ∧ red k (A.val 1 1)=1 := by
  obtain ⟨_,h⟩ := A.prop
  refine ⟨congrFun (congrFun h 0) 0,?_,congrFun (congrFun h 1) 0,congrFun (congrFun h 1) 1⟩
  exact (congrFun (congrFun h 0) 1).trans (by decide)
private def make {k : ℕ} (a : F k 0) (c t : F k 1) : Lifts k := by
  let d := t.val-a.val
  let b := (a.val*d-2)*c.val⁻¹
  have uc := uone c.prop; have inv := ZMod.inv_mul_of_unit c.val uc
  have vb : red k c.val⁻¹=1 := by have e := congrArg (red k) inv; simpa [c.prop] using e
  refine ⟨!![a.val,b;c.val,d],?_,?_⟩
  · simp only [det_fin_two,Matrix.of_apply,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val_fin_one,b,mul_assoc,inv,mul_one]; ring
  · ext i j; fin_cases i <;> fin_cases j <;> simp [C,b,d,a.prop,c.prop,t.prop,vb,map_ofNat]
private def pars {k : ℕ} (A : Lifts k) : F k 0 × F k 1 × F k 1 :=
  (⟨A.val 0 0,(entries A).1⟩,⟨A.val 1 0,(entries A).2.2.1⟩,
    ⟨A.val.trace,by rw [trace_fin_two,map_add,(entries A).1,(entries A).2.2.2,zero_add]; rfl⟩)
private lemma reconstruct {k : ℕ} (A : Lifts k) : make (pars A).1 (pars A).2.1 (pars A).2.2=A := by
  have h := A.prop.1; rw [det_fin_two] at h
  have inv := ZMod.mul_inv_of_unit _ (uone (entries A).2.2.1)
  have entry : (A.val 0 0 * A.val 1 1 - 2) * (A.val 1 0)⁻¹ = A.val 0 1 := calc
    _ = (A.val 0 1*A.val 1 0)*(A.val 1 0)⁻¹ := by congr 1; linear_combination h
    _ = _ := by rw [mul_assoc,inv,mul_one]
  apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [make,pars,trace_fin_two,entry]
private def coordinates (k : ℕ) : Lifts k ≃ F k 0 × F k 1 × F k 1 where
  toFun := pars
  invFun x := make x.1 x.2.1 x.2.2
  left_inv := reconstruct
  right_inv x := by
    rcases x with ⟨a,c,t⟩; apply Prod.ext
    · rfl
    · apply Prod.ext
      · rfl
      · apply Subtype.ext; simp [pars,make,trace_fin_two]
private def liftFiber (k : ℕ) (t : F k 1) := {A : Lifts k // A.val.trace=t.val}
private def fiberEquiv (k : ℕ) (t : F k 1) : liftFiber k t ≃ F k 0 × F k 1 where
  toFun A := ((pars A.val).1,(pars A.val).2.1)
  invFun x := ⟨make x.1 x.2 t,by simp [make,trace_fin_two]⟩
  left_inv x := by apply Subtype.ext; have e : t=(pars x.val).2.2 := Subtype.ext x.prop.symm
                   exact (congrArg (make (pars x.val).1 (pars x.val).2.1) e).trans (reconstruct _)
  right_inv x := rfl

private lemma normal {k : ℕ} (A : Lifts k) : Strict k A.val (C A.val.trace) := by
  let a := A.val 0 0; let b := A.val 0 1; let c := A.val 1 0; let d := A.val 1 1
  let S : Mat (R k) := !![1,a;0,c]
  have uc : IsUnit c := uone (entries A).2.2.1
  have u : IsUnit S := (Matrix.isUnit_iff_isUnit_det _).mpr (by simpa [S,det_fin_two] using uc)
  refine ⟨u.unit,?_,?_⟩
  · rw [u.unit_spec]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [S,a,c,(entries A).1,(entries A).2.2.1]
  · rw [u.unit_spec]; have mat : A.val=!![a,b;c,d] := by
      ext i j; fin_cases i <;> fin_cases j <;> rfl
    have h : a*d-b*c=2 := (Matrix.det_fin_two A.val).symm.trans A.prop.1
    rw [mat]; simp only [S,C,trace_fin_two,mul_fin_two]; ext i j; fin_cases i <;> fin_cases j <;>
      simp only [mul_one,mul_zero,add_zero,Fin.zero_eta,Fin.isValue,Fin.mk_one,of_apply,cons_val',
        cons_val_one,cons_val_fin_one,cons_val_zero,zero_add,mul_neg,one_mul,zero_mul,neg_zero] <;>
      first | linear_combination -h | ring
private lemma strictly {k : ℕ} (A B : Lifts k) : Strict k A.val B.val ↔
    A.val.trace=B.val.trace := by
  constructor
  · rintro ⟨S,_,e⟩
    have eq := congrArg (fun M : Mat (R k) => M*(↑S⁻¹:Mat (R k))) e
    simp only [mul_assoc,Units.mul_inv, mul_one] at eq
    rw [eq,←mul_assoc,Matrix.trace_units_conj]
  · intro ht; obtain ⟨U,rU,u⟩ := normal A; obtain ⟨V,rV,v⟩ := normal B
    rw [ht] at u; let D := (red k).mapMatrix (m:=Fin 2)
    have vi : D (↑V⁻¹)=1 := by
      have e := congrArg D (Units.mul_inv V)
      rw [map_mul,map_one,show D ↑V=1 from rV,one_mul] at e; exact e
    refine ⟨U*V⁻¹,?_,?_⟩
    · change D (U.val*(↑V⁻¹:Mat (R k)))=1; rw [map_mul,show D U.val=1 from rU,vi,one_mul]
    · change A.val*(U.val*(↑V⁻¹:Mat (R k)))=U.val*(↑V⁻¹:Mat (R k))*B.val
      have e := congrArg (fun X : Mat (R k) => (↑V⁻¹:Mat (R k))*X*(↑V⁻¹:Mat (R k))) v
      simp only [←mul_assoc,Units.inv_mul,one_mul] at e
      have e' : (↑V⁻¹:Mat (R k))*B.val=C B.val.trace*(↑V⁻¹:Mat (R k)) := by
        simpa only [mul_assoc,Units.mul_inv,mul_one] using e
      rw [←mul_assoc,u,mul_assoc,mul_assoc,e']
private lemma eight {K : Type*} [CommRing K] : (C (-2:K))^4=Matrix.scalar (Fin 2) (-4) := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [C,pow_succ,Matrix.mul_fin_two,Matrix.scalar]
private lemma eightPow {K : Type*} [CommRing K] : (C (-2:K))^8=Matrix.scalar (Fin 2) 16 := by
  rw [show 8=4*2 by decide,pow_mul,eight,←map_pow]; norm_num
private lemma exactOrder (k : ℕ) : orderOf (C (-2:R k))=8*3^k := by
  let M := C (-2:R k)
  have base : orderOf (C (-2:ZMod 3))=8 := by
    apply (orderOf_eq_iff (by decide : 0<8)).mpr; decide +kernel
  have le (j : ℕ) (hj : 0<j) : M^(8*j)=1 ↔ 3^k∣j := by
    rw [pow_mul]; change ((C (-2:R k))^8)^j=1 ↔ _
    rw [eightPow,←map_pow,←map_one (Matrix.scalar (Fin 2))]
    have inj : Function.Injective (Matrix.scalar (Fin 2) (α:=R k)) := by
      intro a b h; exact congrFun (congrFun h 0) 0
    rw [inj.eq_iff]; have eq : (16:R k)^j=1 ↔ (1:ℕ) ≡ 16^j [MOD 3^(k+1)] := by
      simpa only [Nat.cast_pow,Nat.cast_one,Nat.cast_ofNat,Nat.ModEq.comm] using
        (ZMod.natCast_eq_natCast_iff (16^j) 1 (3^(k+1)))
    rw [eq,Nat.modEq_iff_dvd' (Nat.one_le_pow j 16 (by decide))]
    have gt : 1<16^j := Nat.one_lt_pow hj.ne' (by decide)
    have fp := Nat.finiteMultiplicity_iff.mpr ⟨(by decide : (3:ℕ)≠1),show 0<16^j-1 by omega⟩
    have fj := Nat.finiteMultiplicity_iff.mpr ⟨(by decide : (3:ℕ)≠1),hj⟩
    have v := Nat.multiplicity_pow_sub_pow (p:=3) (by decide) (by decide : 1<16) (by decide)
      (by decide) hj.ne'
    simp only [one_pow] at v
    have val : multiplicity 3 (16-1:ℕ)=1 := multiplicity_eq_of_dvd_of_not_dvd (by decide)
      (by decide)
    rw [fp.pow_dvd_iff_le_multiplicity,v,val,fj.pow_dvd_iff_le_multiplicity]; omega
  apply (orderOf_eq_iff (Nat.mul_pos (by decide) (pow_pos (by decide : 0<3) _))).mpr; constructor
  · exact (le _ (pow_pos (by decide : 0<3) _)).mpr dvd_rfl
  · intro d lt hd e; have mapped := congrArg ((red k).mapMatrix (m:=Fin 2)) e
    rw [map_pow,map_one] at mapped
    have r : (red k).mapMatrix (C (-2:R k))=C (-2:ZMod 3) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [C,map_ofNat]
    rw [r] at mapped; obtain ⟨q,rfl⟩ := base ▸ orderOf_dvd_of_pow_eq_one mapped
    have qp : 0<q := by omega
    have z := Nat.le_of_dvd qp ((le _ qp).mp e); omega

private lemma projective (k j : ℕ) : (∃ a : R k, C (-2:R k)^j=Matrix.scalar (Fin 2) a) ↔ 4∣j := by
  constructor
  · rintro ⟨a,h⟩; have e := congrArg ((red k).mapMatrix (m:=Fin 2)) h
    have rc : (red k).mapMatrix (C (-2:R k))=C (-2:ZMod 3) := by
      ext i l; fin_cases i <;> fin_cases l <;> simp [C,map_ofNat]
    have rs : (red k).mapMatrix (Matrix.scalar (Fin 2) a)=Matrix.scalar (Fin 2) (red k a) := by
      ext i l; fin_cases i <;> fin_cases l <;> simp [Matrix.scalar]
    rw [map_pow,rc,rs] at e
    have per : (C (-2:ZMod 3))^8=1 := by decide +kernel
    have sm : (C (-2:ZMod 3))^j=(C (-2:ZMod 3))^(j%8) := by
      conv_lhs => rw [←Nat.mod_add_div j 8,pow_add,pow_mul,per,one_pow,mul_one]
    rw [sm] at e; let i : Fin 8 := ⟨j%8,Nat.mod_lt _ (by decide)⟩
    have z := (by decide +kernel : ∀ (i : Fin 8) (b : ZMod 3),
      C (-2:ZMod 3)^i.val=Matrix.scalar (Fin 2) b → 4∣i.val) i _ e
    change 4∣j%8 at z; omega
  · rintro ⟨m,rfl⟩; rw [pow_mul,eight,←map_pow]; exact ⟨_,rfl⟩
end
end TernaryFrobenius
open TernaryFrobenius

/-- **Strict conjugacy of ternary lifts of the level-eleven Frobenius at two.**
Let R=ℤ/3ⁿ for n≥1. Consider two-by-two matrices of determinant 2 in R reducing to
$\begin{pmatrix}0&1\\1&1\end{pmatrix}$ modulo 3.
Two are conjugate by a matrix congruent to I precisely when their
traces agree. For every t≡1 mod 3, a representative is
$C_t=\begin{pmatrix}0&-2\\1&t\end{pmatrix}$. There are
3^(n−1) traces, 9^(n−1) matrices of each trace, and 27^(n−1) matrices altogether.
The basis consisting of the first coordinate vector and its image gives the strict
change of basis: if the matrix is $\begin{pmatrix}a&b\\c&d\end{pmatrix}$, then c≡1 is a unit and
(b,d)=((a(t−a)−2)/c,t−a).

The Frobenius at 2 for the form of y²+y=x³−x² has trace −2 and determinant 2 by the
good-prime correspondence. The matrix C₋₂ has fourth power −4I and eighth power 16I;
its projective order is 4 and its linear order is 8·3^(n−1), hence 24 modulo 9.
The other lifts concern one operator, not representations of the global Galois group.

Source: Kenneth Ribet, *Galois representations and modular forms*,
[§§5–6, pp. 12–13](https://arxiv.org/pdf/math/9503219#page=12) and
[§§10–11, pp. 19–21](https://arxiv.org/pdf/math/9503219#page=21). The finite conjugacy
classes and their sizes are computed here. -/
public theorem strict_conjugacy_of_ternary_lifts_of_the_level_eleven_frobenius_at_two (k : ℕ) :
    Nat.card (Lifts k)=27^k ∧ Nat.card {t : R k // red k t=1}=3^k ∧
    (∀ t : R k, red k t=1 → Nat.card {A : Lifts k // A.val.trace=t}=9^k) ∧
    (∀ A : Lifts k,Strict k A.val (C A.val.trace)) ∧
    (∀ A B : Lifts k,Strict k A.val B.val ↔ A.val.trace=B.val.trace) ∧
    orderOf (C (-2:R k))=8*3^k ∧
    (∀ j : ℕ,(∃ a : R k,C (-2:R k)^j=Matrix.scalar (Fin 2) a) ↔ 4∣j) := by
  have sz (j : ℕ) (h : j<3) : Nat.card (F k j)=3^k := by
    rw [Nat.card_congr (param k j h),Nat.card_fin]
  refine ⟨?_,sz 1 (by decide),?_,normal,strictly,exactOrder k,projective k⟩
  · rw [Nat.card_congr (coordinates k),Nat.card_prod,Nat.card_prod,sz 0 (by decide),sz 1
    (by decide),←mul_pow,←mul_pow]; rfl
  · intro t h; change Nat.card (liftFiber k ⟨t,h⟩)=9^k
    rw [Nat.card_congr (fiberEquiv k _),Nat.card_prod,sz 0 (by decide),sz 1 (by decide),←mul_pow]
    rfl
end MetaMathlibExt
