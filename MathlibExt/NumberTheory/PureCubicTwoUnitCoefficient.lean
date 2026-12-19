/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic

/-!
# The quadratic coordinate of powers of a pure cubic unit

## References

* Keith Conrad, *Integral solutions of x³−2y³=1*, §5.
-/

open Polynomial
namespace AdjoinRoot

private lemma cubeLift {R : Type*} [CommRing R] (U : Rˣ) (w : R)
    (base : (↑(U ^ 3) : R) = 1 + 3 * w) (k : ℕ) :
    ∃ b : R, (↑(U^(3^(k+1))) : R)=1+3^(k+1)*(w+3*b) := by
  induction k with
  | zero => exact ⟨0,by simpa using base⟩
  | succ k ih =>
    obtain ⟨b,hb⟩ := ih; let W := w+3*b
    refine ⟨b+3^k*W^2+3^(2*k)*W^3,?_⟩
    rw [pow_succ (3:ℕ) (k+1),pow_mul,Units.val_pow_eq_pow_val,hb]
    dsimp [W]; rw [pow_mul (3:R) 2 k,pow_right_comm (3:R) 2 k,pow_succ,pow_succ]; ring

private lemma unitLinear {R : Type*} [CommRing R] (u : Rˣ) (d w : R)
    (hu : (u : R) = 1 + 3 * d * w) (m : ℤ) :
    ∃ e : R, (↑(u^m) : R)=1+3*d*((m:R)*w+3*e) := by
  have step (j : ℤ) (v : Rˣ) (b k : R) (ev : (v:R)=1+3*d*(b+3*k))
      (e : R) (eq : (↑(u^j):R)=1+3*d*((j:R)*w+3*e)) :
      ∃ f : R, (↑(u^j*v):R)=1+3*d*((j:R)*w+b+3*f) := by
    refine ⟨e+k+d*((j:R)*w+3*e)*(b+3*k),?_⟩; rw [Units.val_mul,ev,eq]; ring
  have inv : (↑(u⁻¹):R)=1+3*d*(-w+3*(d*w^2*(↑(u⁻¹):R))) := by
    have eg : (1+3*d*w)*(↑(u⁻¹):R)=1 := by rw [←hu]; exact u.val_inv
    linear_combination (1-3*d*w)*eg
  induction m using Int.induction_on with
  | zero => exact ⟨0,by simp⟩
  | succ m ih => obtain ⟨e,he⟩ := ih; obtain ⟨k,hk⟩ := step m u w 0 (by simpa using hu) e he
                 exact ⟨k,by rw [zpow_add_one]; push_cast at hk ⊢; linear_combination hk⟩
  | pred m ih => obtain ⟨e,he⟩ := ih; obtain ⟨k,hk⟩ := step (-(m:ℤ)) u⁻¹ (-w) _ inv e he
                 exact ⟨k,by rw [zpow_sub_one]; push_cast at hk ⊢; linear_combination hk⟩

private lemma factor3 (m : ℤ) (hn : m ≠ 0) :
    ∃ j : ℤ, m=3^(padicValInt 3 m)*j ∧ ¬3∣j := by
  obtain ⟨j,e⟩ := padicValInt_dvd (p := 3) m
  refine ⟨j,e,?_⟩; rintro ⟨q,hq⟩
  have D : (3:ℤ)^(padicValInt 3 m+1)∣m := ⟨q,by rw [hq] at e; rw [pow_succ]; linear_combination e⟩
  exact (not_or.mpr ⟨hn,by omega⟩) ((padicValInt_dvd_iff (p := 3) _ _).mp D)

private lemma val3 (k : ℕ) (j : ℤ) (hj : ¬3∣j) :
    padicValInt 3 (3^k*j)=k := by
  induction k with
  | zero => simpa using padicValInt.eq_zero_of_not_dvd hj
  | succ k ih =>
    have h := padicValInt_mul_eq_succ (p := 3) (3^k*j)
      (mul_ne_zero (pow_ne_zero _ (by decide : (3:ℤ)≠0)) (by rintro rfl; exact hj (dvd_zero _)))
    rw [pow_succ,show (3:ℤ)^k*3*j=(3^k*j)*3 by ring]; simpa [ih] using h


private noncomputable abbrev F := (X^3-C 2 : ℤ[X])
private noncomputable abbrev R := AdjoinRoot F
private noncomputable abbrev t : R := root F
private lemma third : t^3=2 := by
  have h := mk_self (f := F); change mk F (X^3-C 2)=0 at h
  simpa only [map_sub,map_pow,mk_X,mk_C,map_ofNat,sub_eq_zero] using h
private noncomputable def unit : Rˣ :=
  ⟨t-1,1+t+t^2,by linear_combination third,by linear_combination third⟩
private noncomputable abbrev coord : R →ₗ[ℤ] ℤ :=
  (lcoeff ℤ 2).comp (modByMonicHom (show F.Monic by monicity!))
private lemma coord2 (a b c : ℤ) : coord (a+b*t+c*t^2)=c := by
  let P : ℤ[X] := C a+C b*X+C c*X^2
  have E : (a:R)+b*t+c*t^2=mk F P := by
    simp only [P,map_add,map_mul,map_pow,mk_C,mk_X,
      show ∀ j : ℤ, of F j=(j:R) from fun j => map_intCast _ j]
  change (modByMonicHom _ _).coeff 2=c
  rw [E,modByMonicHom_mk,(modByMonic_eq_self_iff (show F.Monic by monicity!)).mpr (by
    rw [degree_X_pow_sub_C (by decide : 0<3)]; dsimp [P]; compute_degree!)]
  simp only [P,coeff_add,coeff_C,coeff_C_mul_X,coeff_C_mul_X_pow]; norm_num

/-- **Exact three-adic orders of the quadratic coefficient of every pure cubic unit power.**
In $\mathbb Z[t]$ with $t^3=2$, write $C(n)$ for the coefficient of $t^2$ in $(t-1)^n$.
On indices $3m,3m+1$ with $m\ne0$ the order is $1+v_3(m)$, and at $3m+2$ the coefficient
is one modulo three. Its only zeros among all integer powers are at zero and one.

Source: Keith Conrad, [*Integral solutions of x³−2y³=1*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/x3-2y3=1.pdf), §5, (5.4) and the three cases, pp. 8–9. The exact valuation formulation and discrete proof are derived here. -/
public theorem pure_cubic_two_unit_power_quadratic_coefficient :
    ∃ v : (AdjoinRoot (X^3-C (2:ℤ)))ˣ, (v:AdjoinRoot (X^3-C (2:ℤ)))=root (X^3-C 2)-1 ∧
      let Cc := fun n : ℤ =>
        (modByMonicHom (show (X^3-C (2:ℤ)).Monic by monicity!) (↑(v^n))).coeff 2
      (∀ m : ℤ, m≠0 → padicValInt 3 (Cc (3*m))=1+padicValInt 3 m ∧
        padicValInt 3 (Cc (3*m+1))=1+padicValInt 3 m) ∧
      (∀ m : ℤ, Cc (3*m+2)%3=1) ∧ (∀ n : ℤ, Cc n=0 ↔ n=0 ∨ n=1) := by
  refine ⟨unit,rfl,?_⟩; intro Cc; let w : R := t-t^2
  have base : (↑(unit^3):R)=1+3*w := by change (t-1)^3=1+3*(t-t^2); linear_combination third
  have lin (z : R) (m : ℤ) : coord ((m:R)*z)=m*coord z := by
    simpa only [zsmul_eq_mul,Int.cast_id] using coord.map_smul m z
  have one : coord 1=0 := by simpa using coord2 1 0 0
  have v0 : coord (unit:R)=0 := by simpa [unit,sub_eq_add_neg,add_comm] using coord2 (-1) 1 0
  have cw : coord w= -1 := by simpa [w,sub_eq_add_neg] using coord2 0 1 (-1)
  have cvw : coord ((unit:R)*w)=2 := by
    have e : (unit:R)*w=(-2:R)-t+2*t^2 := by change (t-1)*(t-t^2)=_; linear_combination -third
    rw [e]; simpa [sub_eq_add_neg] using coord2 (-2) (-1) 2
  have cv2 : coord (↑(unit^2):R)=1 := by
    have e : (↑(unit^2):R)=1+(-2:R)*t+t^2 := by change (t-1)^2=_; ring
    rw [e]; simpa using coord2 1 (-2) 1
  have powers (m : ℤ) (mn : m≠0) := factor3 m mn
  have values (m : ℤ) (mn : m≠0) :
      padicValInt 3 (Cc (3*m))=1+padicValInt 3 m ∧
        padicValInt 3 (Cc (3*m+1))=1+padicValInt 3 m := by
    let k := padicValInt 3 m; obtain ⟨j,ej,j3⟩ := powers m mn
    obtain ⟨b,eb⟩ := cubeLift unit w base k
    obtain ⟨e,he⟩ := unitLinear (unit^(3^(k+1))) (3^k) (w+3*b) (by rw [eb,pow_succ]; ring) j
    let d : ℤ := 3^(k+1)
    have p : (unit^(3*m) : Rˣ) = (unit^(3^(k+1):ℕ))^j := by
      rw [←zpow_natCast,←zpow_mul]; congr 1; push_cast; change 3*m=3^(k+1)*j
      rw [pow_succ]; dsimp [k] at *; linear_combination 3*ej
    have h : (↑(unit^(3*m)):R)=1+(d:R)*((j:R)*w+3*((j:R)*b+e)) := by
      rw [p,he]; dsimp [d]; push_cast; ring
    have vals (v : R) (hv : coord v=0) (z : ℤ) (hz : coord (v*w)=z) :
        ∃ a : ℤ, coord (v*(↑(unit^(3*m)):R))=d*(j*z+3*a) := by
      use coord (v*((j:R)*b+e)); rw [h];
      rw [show v*(1+(d:R)*((j:R)*w+3*((j:R)*b+e)))=
        v+(d:R)*((j:R)*(v*w)+(3:ℤ)*(v*((j:R)*b+e))) by push_cast; ring]
      simp only [map_add,lin,hv,hz,zero_add]
    obtain ⟨a,ha⟩ := vals 1 one (-1) (by simpa using cw)
    obtain ⟨a',ha'⟩ := vals (unit:R) v0 2 cvw
    change padicValInt 3 (coord _) = _ ∧ padicValInt 3 (coord _) = _
    simp only [one_mul] at ha; rw [ha,zpow_add_one,Units.val_mul,mul_comm _ (unit:R),ha']
    exact ⟨(val3 (k+1) _ (by omega)).trans (by omega),(val3 (k+1) _ (by omega)).trans (by omega)⟩
  have mod2 (m : ℤ) : Cc (3*m+2)%3=1 := by
    obtain ⟨b,eb⟩ := unitLinear (unit^3) 1 w (by simpa using base) m
    have e : unit^(3*m+2)=(unit^2)*(unit^3)^m := by
      rw [zpow_add,zpow_mul]; change _=(unit^(2:ℤ))*(unit^(3:ℤ))^m; exact mul_comm ..
    change coord (↑(unit^(3*m+2)):R)%3=1
    rw [e,Units.val_mul,eb,show (↑(unit^2):R)*(1+3*1*((m:R)*w+3*b))=
        (↑(unit^2):R)+(3:ℤ)*((↑(unit^2):R)*((m:R)*w+3*b)) by push_cast; ring,map_add,cv2,lin]
    omega
  refine ⟨values,mod2,?_⟩; intro n; constructor
  · intro h; let m := n/3; have cs : n=3*m ∨ n=3*m+1 ∨ n=3*m+2 := by dsimp [m]; omega
    by_contra! ne; rcases cs with e|e|e
    · have V := (values m (by omega)).1; rw [←e,h,padicValInt.zero] at V; omega
    · have V := (values m (by omega)).2; rw [←e,h,padicValInt.zero] at V; omega
    · have V := mod2 m; rw [←e,h] at V; omega
  · rintro (rfl|rfl)
    · simpa [Cc] using one
    · simpa [Cc] using v0

end AdjoinRoot
