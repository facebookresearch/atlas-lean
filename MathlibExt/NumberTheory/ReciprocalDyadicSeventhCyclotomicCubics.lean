/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.Tactic

/-! # Reciprocal cubic factors of the seventh cyclotomic polynomial over the dyadic field -/

namespace MetaMathlibExt
open Polynomial PadicInt
private abbrev Z := ℤ_[2]
private abbrev K := ℚ_[2]
private noncomputable abbrev f {R : Type*} [CommRing R] (u v : R) : R[X] :=
  X^3-C u*X^2+C v*X-1
private lemma mon {R : Type*} [CommRing R] [Nontrivial R] (u v : R) : (f u v).Monic := by
  dsimp only [f]; monicity!
private lemma deg {R : Type*} [CommRing R] [Nontrivial R] (u v : R) : (f u v).natDegree=3 := by
  dsimp only [f]; compute_degree!
private lemma hsv : ∃ u v : Z, u^2+u+2=0 ∧ v= -1-u ∧ toZMod u=0 ∧ toZMod v=1 ∧
    toZModPow 10 u=90 ∧ toZModPow 10 v=933 := by
  let F : ℤ[X] := X^2+X+2
  have A (x : Z) : aeval x F=x^2+x+2 := by simp [F,map_ofNat]
  have D : aeval (0:Z) F.derivative=1 := by simp [F]
  have N : ‖(2:Z)‖<1 := (norm_lt_one_iff_dvd _).mpr dvd_rfl
  obtain ⟨u,H,U,_,_⟩ := hensels_lemma (F:=F) (a:=(0:Z)) (by simpa [A,D] using N)
  rw [A] at H; rw [D,sub_zero,norm_one,norm_lt_one_iff_dvd,← Ideal.mem_span_singleton,
    ← maximalIdeal_eq_span_p,← ker_toZMod,RingHom.mem_ker] at U
  let v := -1-u; have V : toZMod v=1 := by dsimp only [v]; rw [map_sub,map_neg,map_one,U]; decide
  have R : IsUnit (u+91) := PadicInt.isUnit_iff.mpr (le_antisymm (norm_le_one _) (by
    by_contra! h; rw [norm_lt_one_iff_dvd,← Ideal.mem_span_singleton,← maximalIdeal_eq_span_p,
      ← ker_toZMod,RingHom.mem_ker,map_add,map_ofNat,U] at h; revert h; decide))
  have I := R.map (toZModPow 10); rw [map_add,map_ofNat] at I
  have E := congrArg (toZModPow 10) H; rw [map_add,map_add,map_pow,map_ofNat,map_zero] at E
  have B : toZModPow 10 u=90 := by
    apply sub_eq_zero.mp; apply I.mul_left_inj.mp; rw [zero_mul]
    have W : (90:ZMod (2^10))^2+90+2=0 := by decide
    linear_combination E-W
  refine ⟨u,v,H,rfl,U,V,B,?_⟩; dsimp only [v]; rw [map_sub,map_neg,map_one,B]; decide
private lemma liftIrred (u v : Z) (H : toZMod u ≠ toZMod v) : Irreducible (f (u:K) (v:K)) := by
  have roots : ∀ a b : ZMod 2, a≠b → ∀ x : ZMod 2, x^3-a*x^2+b*x-1≠0 := by decide
  have ir : Irreducible (f (toZMod u) (toZMod v)) := by
    apply (irreducible_iff_roots_eq_zero_of_degree_le_three (by rw [deg]; decide) (by rw [deg])).mpr
    apply Multiset.eq_zero_of_forall_notMem; intro x h; have X := (mem_roots (mon _ _).ne_zero).mp h
    exact roots _ _ H x (by simpa [IsRoot.def,f] using X)
  have M : Irreducible ((f u v).map toZMod) := by simpa [f] using ir
  have Q := (mon u v).irreducible_iff_irreducible_map_fraction_map (K:=K) |>.mp
    (Polynomial.Monic.irreducible_of_irreducible_map toZMod _ (mon u v) M)
  simpa [f] using Q
private lemma product {R : Type*} [Field R] [CharZero R] (u : R) (H : u ^ 2 + u + 2 = 0) :
    cyclotomic 7 R=f u (-1-u)*f (-1-u) u := by
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  rw [cyclotomic_prime]; simp only [Finset.sum_range_succ]; dsimp only [f]
  have U := congrArg (C (R:=R)) H
  simp only [map_add,map_zero,map_pow,map_ofNat] at U
  simp only [map_sub,map_neg,map_one]; linear_combination (X^4+2*X^3+X^2)*U
private lemma noOther (u v : Z) (H : u ^ 2 + u + 2 = 0) (V : v = -1 - u) (U0 : toZMod u = 0)
    (V1 : toZMod v = 1) (k : ℕ) (x : ZMod (2 ^ k)) :
    x^2+x+2=0 ↔ x=toZModPow k u ∨ x=toZModPow k v := by
  let U := toZModPow k u; let W := toZModPow k v
  have A := congrArg (toZModPow k) H; rw [map_add,map_add,map_pow,map_ofNat,map_zero] at A
  have hW : W= -1-U := by dsimp [W,U]; rw [V,map_sub,map_neg,map_one]
  have eq : x^2+x+2=(x-U)*(x-W) := by rw [hW]; linear_combination A
  have un : IsUnit (u-v) := PadicInt.isUnit_iff.mpr (le_antisymm (norm_le_one _) (by
    by_contra! h; rw [norm_lt_one_iff_dvd,← Ideal.mem_span_singleton,← maximalIdeal_eq_span_p,
      ← ker_toZMod,RingHom.mem_ker,map_sub,U0,V1] at h; revert h; decide))
  rw [eq]; change _ ↔ x=U ∨ x=W; constructor
  · intro h; let z := (x.val:Z)
    have Z0 : toZModPow k z=x := (map_natCast _ _).trans (ZMod.natCast_zmod_val _)
    have L : IsUnit ((z-v)+ -(z-u)) := by convert un using 1; ring
    obtain T|T := IsLocalRing.isUnit_or_isUnit_of_isUnit_add L
    · have Q := T.map (toZModPow k); rw [map_sub,Z0] at Q
      left; exact sub_eq_zero.mp (Q.mul_left_inj.mp (h.trans (zero_mul _).symm))
    · have T' : IsUnit (z-u) := by simpa only [neg_neg] using T.neg
      have Q := T'.map (toZModPow k); rw [map_sub,Z0] at Q
      right; exact sub_eq_zero.mp (Q.mul_right_inj.mp (h.trans (mul_zero _).symm))
  · rintro (rfl|rfl) <;> simp

private lemma orbit {L : Type*} [Field L] [CharZero L] (u z : L) (U : u ^ 2 + u + 2 = 0)
    (Z : z ^ 3 - u * z ^ 2 + (-1 - u) * z - 1 = 0) :
    f u (-1-u)=(X-C z)*(X-C (z^2))*(X-C (z^4)) ∧
    f (-1-u) u=(X-C (z^3))*(X-C (z^5))*(X-C (z^6)) := by
  have s : z+z^2+z^4=u := by linear_combination (z+u)*Z+(z^2+z)*U
  have e : z^7=1 := by
    have eq := congrArg (eval z) (product u U)
    have h0 : eval z (f u (-1-u))=0 := by simpa [f] using Z
    rw [eval_mul,h0,zero_mul] at eq
    exact ((isRoot_cyclotomic_iff_charZero (by decide : 0<7)).mp eq).pow_eq_one
  have t : z^3+z^5+z^6= -1-u := by
    have P := congrArg (eval z) (product u U)
    have h0 : eval z (f u (-1-u))=0 := by simpa [f] using Z
    rw [eval_mul,h0,zero_mul] at P
    let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
    rw [cyclotomic_prime] at P
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,eval_add,eval_zero,
      eval_pow,eval_X] at P
    linear_combination P-s
  have S := congrArg (C (R:=L)) s; have T := congrArg (C (R:=L)) t
  have E := congrArg (C (R:=L)) e
  simp only [map_add,map_one,map_pow,map_sub,map_neg] at S T E
  have P (k : ℕ) : (C z)^(7+k)=(C z)^k := by rw [pow_add,E,one_mul]
  simp only [f,map_sub,map_neg,map_one,map_pow]
  constructor
  · linear_combination X^2*S-X*T+E
  · have s8 := P 1; have s9 := P 2; have s11 := P 4; have s14 := P 7
    linear_combination X^2*T-X*S-X*s8-X*s9-X*s11+s14+E

/-- **The reciprocal dyadic cubic factors of the seventh cyclotomic polynomial.**
Over $\mathbb Q_2$, $\Phi_7=(X^3-uX^2+vX-1)(X^3-vX^2+uX-1)$, where $u,v\in\mathbb Z_2$ are the even
and odd roots of $T^2+T+2=0$; their residues give the coefficients at every depth, and modulo
$1024$, $u\equiv90$ and $v\equiv933$. Inverting the primitive seventh roots exchanges the two cubic
factors.

Source: K. Conrad, [*Cyclotomic extensions*](https://kconrad.math.uconn.edu/blurbs/galoistheory/cyclotomic.pdf),
Examples 2.9 and 5.6, pp. 5, 11, for the cubic factors modulo $2$ and their Frobenius orbits.
The dyadic coefficients, factorization and compatible higher residues are derived here. -/
public theorem the_two_reciprocal_dyadic_cubic_factors_of_the_seventh_cyclotomic_polynomial :
    ∃ u v : ℤ_[2], u^2+u+2=0 ∧ v= -1-u ∧ toZMod u=0 ∧ toZMod v=1 ∧
      toZModPow 10 u=90 ∧ toZModPow 10 v=933 ∧
      (∀ k : ℕ, ∀ x : ZMod (2^k), x^2+x+2=0 ↔ x=toZModPow k u ∨ x=toZModPow k v) ∧
      let P (a b : ℚ_[2]) := X^3-C a*X^2+C b*X-1
      cyclotomic 7 ℚ_[2]=P u v*P v u ∧ Irreducible (P u v) ∧ Irreducible (P v u) ∧
      ∃ z : AlgebraicClosure ℚ_[2], IsPrimitiveRoot z 7 ∧
        (P u v).map (algebraMap ℚ_[2] _)=(X-C z)*(X-C (z^2))*(X-C (z^4)) ∧
        (P v u).map (algebraMap ℚ_[2] _)=(X-C (z^3))*(X-C (z^5))*(X-C (z^6)) := by
  obtain ⟨u,v,H,V,U0,V1,B,D⟩ := hsv
  have dist : toZMod u≠toZMod v := by rw [U0,V1]; decide
  have U : (u:K)^2+u+2=0 := by exact_mod_cast congrArg PadicInt.Coe.ringHom H
  have T : (v:K)= -1-u := by rw [V]; push_cast; rfl
  have pair : cyclotomic 7 K=f (u:K) (v:K)*f (v:K) (u:K) := by rw [T]; exact product _ U
  refine ⟨u,v,H,V,U0,V1,B,D,noOther u v H V U0 V1,pair,liftIrred _ _ dist,
    liftIrred _ _ dist.symm,?_⟩
  let L := AlgebraicClosure K; let i := algebraMap K L
  obtain ⟨z,Z⟩ := IsAlgClosed.exists_aeval_eq_zero L (f (u:K) (v:K)) (by
    rw [degree_eq_natDegree (mon _ _).ne_zero,deg]; decide)
  have P := congrArg (aeval z) pair; rw [map_mul,Z,zero_mul] at P
  have root : IsPrimitiveRoot z 7 :=
    (isRoot_cyclotomic_iff_charZero (by decide : 0<7)).mp (by
      rw [IsRoot.def,← map_cyclotomic 7 i,eval_map]; exact P)
  have U' := congrArg i U; have T' := congrArg i T
  rw [map_add,map_add,map_ofNat,map_pow,map_zero] at U'
  rw [map_sub,map_neg,map_one] at T'
  have Z' : z^3-i (u:K)*z^2+i (v:K)*z-1=0 := by simpa [f,i] using Z
  rw [T'] at Z'; have E := orbit _ _ U' Z'; refine ⟨z,root,?_,?_⟩
  · change (f _ _).map i=_
    simpa only [f,Polynomial.map_sub,Polynomial.map_add,Polynomial.map_pow,
      Polynomial.map_mul,Polynomial.map_one,map_X,map_C,T'] using E.1
  · change (f _ _).map i=_
    simpa only [f,Polynomial.map_sub,Polynomial.map_add,Polynomial.map_pow,
      Polynomial.map_mul,Polynomial.map_one,map_X,map_C,T'] using E.2

end MetaMathlibExt
