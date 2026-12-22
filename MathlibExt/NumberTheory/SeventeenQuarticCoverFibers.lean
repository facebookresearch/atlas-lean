/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.RationalTorsionReduction
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Tactic

namespace MetaMathlibExt
namespace SeventeenCovers
open Finset WeierstrassCurve WeierstrassCurve.Affine
/-- The coefficients of the quartic term and the constant term. -/
@[expose] public def coeff : Fin 3 → ℤ × ℤ := ![(68,-1),(34,-2),(-34,2)]
/-- The second curve in the two-isogeny descent. -/
@[expose] public def W : WeierstrassCurve ℤ := ⟨0,0,0,-68,0⟩
private abbrev G := (W⁄ℚ).Point
/-- The finite chart v²=au⁴+b. -/
public abbrev affine (F : Type*) [Field F] (a b : F) := {v : F × F // v.2^2=a*v.1^4+b}
/-- The square roots of a field element. -/
public abbrev roots {F : Type*} [Field F] (a : F) := {v : F // v^2=a}
private abbrev curve (F : Type*) [Field F] (c : F) := {v : F × F // v.2^2=v.1^3+c*v.1}
private def sqFiber {F : Type*} [Field F] {a b X Y : F} (ha : a ≠ 0) (hx : X ≠ 0)
    (eq : Y ^ 2 = X ^ 3 + a * b * X) : {w : affine F a b // a * w.val.1 ^ 2 = X ∧
      a * w.val.1 * w.val.2 = Y} ≃
    roots (X/a) where
  toFun w := ⟨w.val.val.1,(eq_div_iff ha).mpr ((mul_comm ..).trans w.prop.1)⟩
  invFun u := by
    have e := (eq_div_iff ha).mp u.prop; have nu : u.val≠0 := by intro h; rw [h] at e; simp_all
    refine ⟨⟨(u.val,Y/(a*u.val)),?_⟩,?_,?_⟩
    · change (Y/(a*u.val))^2=a*u.val^4+b; field_simp; rw [eq]
      linear_combination -(X^2+X*(u.val^2*a)+(u.val^2*a)^2+a*b)*e
    · linear_combination e
    · change a*u.val*(Y/(a*u.val))=Y; field_simp
  left_inv w := by
    apply Subtype.ext; apply Subtype.ext; refine Prod.ext rfl ?_
    have e := w.prop.1; have nu : w.val.val.1≠0 := by intro h; rw [h] at e; simp_all
    change Y/(a*w.val.val.1)=w.val.val.2; rw [div_eq_iff (mul_ne_zero ha nu)]
    linear_combination -w.prop.2
  right_inv _ := rfl
private def splitFiber {F : Type*} [Field F] (g : F → F) :
    {w : F × F // w.2^2=g w.1} ≃ Σ u : F, roots (g u) where
  toFun w := ⟨w.val.1,w.val.2,w.prop⟩
  invFun w := ⟨(w.1,w.2.val),w.2.prop⟩
  left_inv _ := rfl
  right_inv _ := rfl
section Counting
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
local notation "χ" => quadraticChar F
local notation "N" => (Fintype.card F : ℤ)
private lemma sqrtCount (odd : ringChar F ≠ 2) (a : F) : (Nat.card (roots a):ℤ) = 1 + χ a := by
  change (Nat.card ↥{x : F | x^2=a}:ℤ)=_
  rw [Nat.card_eq_fintype_card,←Set.toFinset_card,quadraticChar_card_sqrts odd]; ring
private lemma summation (odd : ringChar F ≠ 2) (g : F → F) :
    (Nat.card {w : F × F // w.2^2=g w.1}:ℤ)=N+∑ x,χ (g x) := by
  rw [Nat.card_congr (splitFiber g),Nat.card_sigma,Nat.cast_sum]
  simp_rw [sqrtCount odd]; simp [sum_add_distrib]
private lemma corr (odd : ringChar F ≠ 2) (two : (2 : F) ≠ 0) (c : F) (hc : c ≠ 0) :
    ∑ x,χ (x^2+c)= -1 := by
  let e : {w : F × F // w.2^2=w.1^2+c} ≃ Fˣ :=
    { toFun := fun w => Units.mk0 (w.val.2-w.val.1) (by
        intro h; have t := sub_eq_zero.mp h; have y := w.prop; rw [t] at y
        exact hc (by linear_combination -y))
      invFun := fun z => ⟨((c/(z:F)-z)/2,(c/(z:F)+z)/2),by field_simp; ring⟩
      left_inv := by
        rintro ⟨⟨x,y⟩,h⟩; have hy : y-x≠0 := by
          intro z; rw [sub_eq_zero.mp z] at h; exact hc (by linear_combination -h)
        have yy : c/(y-x)=y+x := (div_eq_iff hy).mpr (by linear_combination -h)
        apply Subtype.ext; apply Prod.ext
        · change (c/(y-x)-(y-x))/2=x; rw [yy]; field_simp; ring
        · change (c/(y-x)+(y-x))/2=y; rw [yy]; field_simp; ring
      right_inv := fun z => by
        apply Units.ext; change ((c/(z:F)+z)/2)-((c/(z:F)-z)/2)=_
        ring_nf; field_simp }
  have co := summation odd (fun x : F => x^2+c)
  rw [Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_units,
    Nat.cast_sub Fintype.card_pos] at co
  change N-1=N+∑ x,χ (x^2+c) at co; linarith
private lemma counts (odd : ringChar F ≠ 2) (two : (2 : F) ≠ 0) (a b : F)
    (ha : a ≠ 0) (hb : b ≠ 0) :
    (Nat.card (affine F a b):ℤ)=Nat.card (curve F (a*b))-χ a ∧
    Nat.card (affine F a b)+Nat.card (roots a)=Nat.card (curve F (a*b))+1 := by
  have scale (v : F) : χ (v/a)=χ a*χ v := by
    have h : χ (v/a)*χ a=χ v := by rw [←map_mul,div_mul_cancel₀ _ ha]
    linear_combination (χ a)*h-(χ (v/a))*(quadraticChar_sq_one ha)
  have sf (X : F) : (Nat.card {u : F // a*u^2=X}:ℤ)=1+χ a*χ X := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight (fun u =>
      (show a*u^2=X ↔ u^2=X/a by rw [eq_div_iff ha,mul_comm a]))),
      sqrtCount odd,scale]
  have fib (X : F) : (∑ u : {u : F // a*u^2=X},χ (a*u.val^4+b))=(1+χ a*χ X)*(χ a*χ (X^2+a*b)) := by
    have value (u : {u : F // a*u^2=X}) : a*u.val^4+b=(X^2+a*b)/a := by
      rw [eq_div_iff ha]; linear_combination (a*u.val^2+X)*u.prop
    simp_rw [value,scale]; rw [sum_const,card_univ,nsmul_eq_mul,Fintype.card_eq_nat_card,sf]
  have each (X : F) : (1+χ a*χ X)*(χ a*χ (X^2+a*b))=χ a*χ (X^2+a*b)+χ (X^3+a*b*X) := by
    rw [show X^3+a*b*X=X*(X^2+a*b) by ring,map_mul]; linear_combination
      (χ X)*(χ (X^2+a*b))*quadraticChar_sq_one ha
  have orig := summation odd (fun u : F => a*u^4+b)
  have target := summation odd (fun X : F => X^3+a*b*X)
  rw [←Fintype.sum_fiberwise (fun u : F => a*u^2),Finset.sum_congr rfl (fun X _ => fib X),
    Finset.sum_congr rfl (fun X _ => each X),sum_add_distrib,←mul_sum,
      corr odd two _ (mul_ne_zero ha hb)] at orig
  change (Nat.card (affine F a b):ℤ)=_ at orig; change (Nat.card (curve F (a*b)):ℤ)=_ at target
  have d := sqrtCount odd a; constructor
  · linarith
  · omega
end Counting

/-- An affine chart and the additional points with s=0 on the reciprocal chart. -/
public abbrev complete (K : Type*) [Field K] (i : Fin 3) :=
  affine K (coeff i).1 (coeff i).2 ⊕ roots ((coeff i).1:K)
private lemma ab (i : Fin 3) :
    (coeff i).1*(coeff i).2= -68 := (by decide : ∀ j : Fin 3,(coeff j).1*(coeff j).2= -68) i
private lemma abK (K : Type*) [Field K] (i : Fin 3) : ((coeff i).1:K)*(coeff i).2= -68 :=
  by simpa only [Int.cast_mul,Int.cast_neg,Int.cast_ofNat] using congrArg (Int.cast : ℤ → K) (ab i)
private lemma smooth (K : Type*) [Field K] {a b : K} (na : a ≠ 0) (nb : b ≠ 0) (two : (2 : K) ≠ 0)
    (u v : K) (h : v ^ 2 = a * u ^ 4 + b) : 2 * v ≠ 0 ∨ 4 * a * u ^ 3 ≠ 0 := by
  by_cases z : v=0
  · right; have nu : u≠0 := by rintro rfl; simp [z] at h; exact nb h.symm
    have n4 : (4:K)≠0 := by convert mul_ne_zero two two using 1; norm_num
    exact mul_ne_zero (mul_ne_zero n4 na) (pow_ne_zero _ nu)
  · exact Or.inl (mul_ne_zero two z)
private lemma mainCount {K : Type*} [Field K] [Fintype K] [DecidableEq K] (i : Fin 3)
    (odd : ringChar K ≠ 2) (good : (68 : K) ≠ 0) :
    Nat.card (complete K i)=Nat.card (W⁄K).Point ∧
    (Nat.card (affine K (coeff i).1 (coeff i).2):ℤ)=Nat.card (W⁄K).Point-1-quadraticChar K
      (coeff i).1 := by
  have two : (2:K)≠0 := by intro z; apply good; linear_combination 34*z
  have prod := abK K i; have pos : ((coeff i).1:K)*(coeff i).2≠0 := prod ▸ neg_ne_zero.mpr good
  have H := counts odd two _ _ (mul_ne_zero_iff.mp pos).1 (mul_ne_zero_iff.mp pos).2
  have el : (W⁄K).IsElliptic := by
    apply (isElliptic_iff _).mpr; apply isUnit_iff_ne_zero.mpr
    change (W.map (Int.castRingHom K)).Δ≠0; rw [map_Δ]; have e : W.Δ=2^6*68^3 := by decide +kernel
    rw [e,map_mul,map_pow,map_pow,map_ofNat,map_ofNat]
    exact mul_ne_zero (pow_ne_zero _ two) (pow_ne_zero _ good)
  have co : Nat.card (W⁄K).Point=Nat.card (curve K (-68))+1 := by
    rw [Affine.natCard_point_eq_natCard_affineSolutions_add_one]; congr 1
    apply Nat.card_congr; apply Equiv.subtypeEquivRight; intro u; rw [equation_iff]; simp [W]
  rw [prod] at H; rw [co,Nat.card_sum]; exact ⟨H.2,by push_cast; linarith [H.1]⟩
@[expose] public local instance p5 : Fact (Nat.Prime 5) := ⟨by decide⟩
@[expose] public local instance p17 : Fact (Nat.Prime 17) := ⟨by decide⟩
private lemma finiteFive (i : Fin 3) : Nat.card (affine (ZMod 5) (coeff i).1 (coeff i).2)=
    (![2,0,0] : Fin 3 → ℕ) i ∧ Nat.card (complete (ZMod 5) i)=2 := by
  fin_cases i <;> rw [Nat.card_sum,Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card] <;> decide +kernel
private lemma squareLift (p : ℕ) [Fact p.Prime] (b a : ℤ)
    (h : ‖(a ^ 2 - b : ℤ_[p])‖ < ‖(2 * a : ℤ_[p])‖ ^ 2) : ∃ v : ℚ_[p], v ^ 2 = b := by
  let F : Polynomial ℤ := Polynomial.X^2-Polynomial.C b
  obtain ⟨u,hu,_,_,_⟩ := hensels_lemma (F:=F) (a:=(a:ℤ_[p])) (by
    simpa [F,Polynomial.derivative_sub,Polynomial.derivative_pow,map_ofNat] using h)
  have eq : u^2=(b:ℤ_[p]) := by simpa [F,sub_eq_zero] using hu
  exact ⟨(algebraMap ℤ_[p] ℚ_[p]) u,by
    simpa only [map_pow,map_intCast] using congrArg (algebraMap ℤ_[p] ℚ_[p]) eq⟩
private lemma dyadic (i : Fin 3) : Nonempty (complete ℚ_[2] i) := by
  let k : Fin 3 → ℤ := ![-47,69233,-375743]
  have div (i : Fin 3) : (8:ℤ)∣1-k i := (by decide : ∀ j, (8:ℤ)∣1-k j) i
  obtain ⟨q,hq⟩ := div i
  have e : 1-(k i:ℤ_[2])=8*(q:ℤ_[2]) := by exact_mod_cast hq
  have val : ‖(2:ℤ_[2])‖=(2:ℝ)⁻¹ := PadicInt.norm_p (p:=2)
  obtain ⟨u,hu⟩ := squareLift 2 (k i) 1 (by
    push_cast; rw [one_pow,e,mul_one,show (8:ℤ_[2])=2^3 by norm_num,norm_mul,norm_pow,val];
    nlinarith [PadicInt.norm_le_one (q:ℤ_[2])])
  fin_cases i
  · refine ⟨Sum.inl ⟨(1/4,u/8),?_⟩⟩; norm_num [coeff] at ⊢
    change u^2= -47 at hu; linear_combination hu/64
  · refine ⟨Sum.inl ⟨(19,8*u),?_⟩⟩; norm_num [coeff] at ⊢
    change u^2=69233 at hu; linear_combination 64*hu
  · refine ⟨Sum.inl ⟨(29,8*u),?_⟩⟩; norm_num [coeff] at ⊢
    change u^2= -375743 at hu; linear_combination 64*hu
private lemma atSeventeen (i : Fin 3) : Nonempty (complete ℚ_[17] i) := by
  let s : Fin 3 → ℤ := ![4,7,6]; let b := (coeff i).2
  have div : (17:ℤ)∣(s i)^2-b := (by decide : ∀ j,(17:ℤ)∣(s j)^2-(coeff j).2) i
  have nd : ¬(17:ℤ)∣2*s i := (by decide : ∀ j,¬(17:ℤ)∣2*s j) i
  have d : ‖((2*s i:ℤ):ℤ_[17])‖=1 := le_antisymm (PadicInt.norm_le_one _)
    (le_of_not_gt fun h => nd ((PadicInt.norm_int_lt_one_iff_dvd ..).mp h))
  obtain ⟨v,h⟩ := squareLift 17 b (s i) (by
    push_cast at d; rw [d,one_pow]; norm_cast; exact (PadicInt.norm_int_lt_one_iff_dvd ..).mpr div)
  refine ⟨Sum.inl ⟨(0,v),?_⟩⟩; simpa [b] using h
private lemma realPt (i : Fin 3) : Nonempty (complete ℝ i) := by
  fin_cases i
  · exact ⟨Sum.inr ⟨Real.sqrt 68,Real.sq_sqrt (by norm_num)⟩⟩
  · exact ⟨Sum.inr ⟨Real.sqrt 34,Real.sq_sqrt (by norm_num)⟩⟩
  · exact ⟨Sum.inl ⟨(0,Real.sqrt 2),by norm_num [coeff]⟩⟩
private lemma exceptional (i : Fin 3) : ¬IsSquare ((coeff i).1:ℚ) ∧ ¬IsSquare ((coeff i).2:ℚ) :=
  (by decide +kernel : ∀ j : Fin 3,¬IsSquare ((coeff j).1:ℚ) ∧ ¬IsSquare ((coeff j).2:ℚ)) i
private lemma leastDegree (i : Fin 3) : ∃ (K : Type) (_ : Field K) (_ : Algebra ℚ K),
    Module.finrank ℚ K=2 ∧ Nonempty (complete K i) := by
  let c := ((coeff i).2 : ℚ); let ns : Fact (¬IsSquare c) := ⟨(exceptional i).2⟩
  let K := QuadraticAlgebra ℚ c 0
  refine ⟨K,inferInstance,inferInstance,?_,?_⟩
  · rw [Module.finrank_eq_card_basis (QuadraticAlgebra.basis c 0),Fintype.card_fin]
  · refine ⟨Sum.inl ⟨(0,QuadraticAlgebra.omega),?_⟩⟩
    change (QuadraticAlgebra.omega : K)^2=(↑(coeff i).1:K)*0^4+↑(coeff i).2
    simp only [zero_pow (by decide : 4≠0),mul_zero,zero_add]
    change (⟨0,1⟩ : K)^2=algebraMap ℚ K c
    rw [pow_two]; apply QuadraticAlgebra.ext <;> simp [K]


private abbrev red (p : ℕ) [Fact p.Prime] := (W⁄(ZMod p)).Point
@[expose] public local instance p3 : Fact (Nat.Prime 3) := ⟨by decide⟩
private lemma good3 : ¬(3:ℤ)∣W.Δ := by decide +kernel
private lemma good5 : ¬(5:ℤ)∣W.Δ := by decide +kernel
private lemma redCount (p : ℕ) [Fact p.Prime] (hp : ¬(p:ℤ)∣W.Δ) :
    Nat.card (red p)=Fintype.card (curve (ZMod p) (-68))+1 := by
  have el : (W⁄(ZMod p)).IsElliptic := by
    rw [isElliptic_iff]; change IsUnit ((W.map (Int.castRingHom (ZMod p))).Δ)
    rw [map_Δ,isUnit_iff_ne_zero]; exact fun e => hp ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp e)
  rw [Affine.natCard_point_eq_natCard_affineSolutions_add_one,←Nat.card_eq_fintype_card]; congr 1
  apply Nat.card_congr; apply Equiv.subtypeEquivRight; intro u; rw [equation_iff]; simp [W]
private lemma n3 : Nat.card (red 3)=4 := by rw [redCount 3 good3]; decide +kernel
private lemma n5 : Nat.card (red 5)=2 := by rw [redCount 5 good5]; decide +kernel
private abbrev Tor (m : ℕ) := Submodule.torsionBy ℤ G (m:ℤ)
private noncomputable def reduction (p m : ℕ) [Fact p.Prime] (h : ¬(p:ℤ)∣W.Δ) (c : p.Coprime m) :
    Tor m →+ red p := (Submodule.torsionBy ℤ (red p) (m:ℤ)).subtype.toAddMonoidHom.comp
      (W.reduceRationalTorsion p h c)
private lemma orderDvdFiber (p m : ℕ) [Fact p.Prime] (h : ¬(p:ℤ)∣W.Δ) (c : p.Coprime m)
    (x : G) (hx : m • x = 0) : addOrderOf x ∣ Nat.card (red p) := by
  let t : Tor m := ⟨x,by rw [Submodule.mem_torsionBy_iff,natCast_zsmul]; exact hx⟩
  let f := reduction p m h c; have fi : Function.Injective f :=
    Subtype.val_injective.comp (W.reduceRationalTorsion_injective _ h c)
  apply addOrderOf_dvd_of_nsmul_eq_zero
  have hz := addOrderOf_dvd_iff_nsmul_eq_zero.mp (addOrderOf_dvd_natCard (f t))
  have w : Nat.card (red p) • t=0 := by
    apply fi; rw [map_nsmul,map_zero]; exact hz
  exact congrArg Subtype.val w
private lemma torsionKilled (x : G) (h : IsOfFinAddOrder x) : 2 • x=0 := by
  have cop : (5:ℕ).Coprime (addOrderOf x) := by
    apply (Nat.Prime.coprime_iff_not_dvd p5.out).mpr; rintro ⟨k,e⟩
    have z : 5 • (k • x)=0 := by rw [←mul_nsmul,mul_comm,←e,addOrderOf_nsmul_eq_zero]
    have a := orderDvdFiber 3 5 good3 (by decide) _ z; rw [n3] at a
    have b := addOrderOf_dvd_of_nsmul_eq_zero z
    have o : addOrderOf (k • x)=1 := Nat.eq_one_of_dvd_one (Nat.dvd_gcd a b)
    have zero := AddMonoid.addOrderOf_eq_one_iff.mp o
    have dv := addOrderOf_dvd_of_nsmul_eq_zero zero
    have hn := h.addOrderOf_pos; have le := Nat.le_of_dvd (by omega : 0<k) dv; omega
  apply addOrderOf_dvd_iff_nsmul_eq_zero.mp; rw [←n5]
  exact orderDvdFiber 5 _ good5 cop x (addOrderOf_nsmul_eq_zero x)
private lemma zeroPoint : (W⁄ℚ).Nonsingular 0 0 := by norm_num [nonsingular_iff,equation_iff,W]
private lemma onlyTwo (x : G) (h : IsOfFinAddOrder x) : x=0 ∨ x=Point.some 0 0 zeroPoint := by
  cases x with
  | zero => exact Or.inl rfl
  | some X Y H =>
    have z := torsionKilled _ h; rw [two_nsmul] at z
    have ne : Y=(W⁄ℚ).negY X Y := by
      by_contra hy; rw [Point.add_self_of_Y_ne hy] at z; exact Point.some_ne_zero _ z
    have y : Y=0 := by simp [W,negY] at ne; linarith
    have e : 0=X^3+(-68)*X := by simpa [W,y,equation_iff] using H.1
    have p : X*(X^2-68)=0 := by linear_combination -e
    have x : X=0 := (mul_eq_zero.mp p).resolve_right fun u =>
      (by decide +kernel : ¬IsSquare (68:ℚ)) ⟨X,by linear_combination -u⟩
    subst X; subst Y; exact Or.inr rfl
private def rationalW (X Y : ℚ) (h : Y ^ 2 = X ^ 3 - 68 * X) : G := by
  apply Point.some X Y; apply (equation_iff_nonsingular_of_Δ_ne_zero (by decide +kernel)).mp
  rw [equation_iff]; simp [W]; linear_combination h
private def mapPoint (i : Fin 3) (w : affine ℚ (coeff i).1 (coeff i).2) : G := by
  let a := ((coeff i).1:ℚ); let b := ((coeff i).2:ℚ); let u := w.val.1; let v := w.val.2
  apply rationalW (a*u^2) (a*u*v)
  have e : v^2=a*u^4+b := w.prop; have f : a*b= -68 := abK ℚ i
  linear_combination a^2*u^2*e+(a*u^2)*f
private lemma noPoint (i : Fin 3) (tor : ∀ x : G, IsOfFinAddOrder x) : IsEmpty (complete ℚ i) := by
  refine ⟨fun w => ?_⟩; rcases w with ⟨w,h⟩|⟨v,h⟩
  · have t := onlyTwo (mapPoint i ⟨w,h⟩) (tor _); rcases t with t|t
    · exact Point.some_ne_zero _ t
    · have e : ((coeff i).1:ℚ)*w.1^2=0 := (Point.some.inj t).1
      have a : ((coeff i).1:ℚ)≠0 := fun z => (exceptional i).1 (z ▸ IsSquare.zero)
      have x : w.1=0 := pow_eq_zero_iff (by decide : (2:ℕ)≠0) |>.mp
        ((mul_eq_zero.mp e).resolve_left a)
      apply (exceptional i).2; exact ⟨w.2,by simpa only [x,zero_pow (by decide : 4≠0),mul_zero,
        zero_add,pow_two] using h.symm⟩
  · exact (exceptional i).1 ⟨v,by simpa only [pow_two] using h.symm⟩
/-- The curve y²=x³+17x on the other side of the two-isogeny. -/
@[expose] public def source : WeierstrassCurve ℚ := ⟨0,0,0,17,0⟩
private lemma transfer (rankZero : ∀ x : source.toAffine.Point, IsOfFinAddOrder x)
    (φ : G →+ source.toAffine.Point) (ker : ∀ x,φ x=0 → 2 • x=0) (x : G) : IsOfFinAddOrder x := by
  obtain ⟨n,hn,h⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp (rankZero (φ x))
  have h2 := ker (n • x) (by rw [map_nsmul,h]); exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr
    ⟨n*2,by omega,by rw [mul_nsmul,h2]⟩


/-- The simple-point lifting theorem for the affine chart with integral coefficients. -/
public def Lifting (p : ℕ) [Fact p.Prime] := ∀ a b : ℤ,∀ u v : ZMod p,
  v^2=a*u^4+b → (2*v≠0 ∨ 4*a*u^3≠0) → Nonempty (affine ℚ_[p] a b)
private lemma reciprocal {K : Type*} [Field K] (i : Fin 3) :
    Nonempty (affine K (coeff i).2 (coeff i).1) → Nonempty (complete K i) := by
  rintro ⟨⟨⟨s,w⟩,e⟩⟩; by_cases z : s=0
  · subst s; exact ⟨Sum.inr ⟨w,by simpa using e⟩⟩
  · refine ⟨Sum.inl ⟨(1/s,w/s^2),?_⟩⟩; change (w/s^2)^2=_*(1/s)^4+_
    change w^2=_*s^4+_ at e; field_simp; linear_combination e
private lemma everywhere (i : Fin 3) (p : ℕ) [hp : Fact p.Prime] (lift : Lifting p) :
    Nonempty (complete ℚ_[p] i) := by
  by_cases p2 : p=2
  · subst p; exact dyadic i
  by_cases p17 : p=17
  · subst p; exact atSeventeen i
  have two : (2:ZMod p)≠0 := fun e => p2 ((Nat.prime_dvd_prime_iff_eq hp.out (by decide)).mp
    ((ZMod.natCast_eq_zero_iff 2 p).mp e))
  have big : (68:ZMod p)≠0 := by
    have x : (17:ZMod p)≠0 := fun e => p17 ((Nat.prime_dvd_prime_iff_eq hp.out (by decide)).mp
      ((ZMod.natCast_eq_zero_iff 17 p).mp e))
    convert mul_ne_zero (pow_ne_zero 2 two) x using 1; norm_num
  have eq := (mainCount (K:=ZMod p) i (by rwa [ZMod.ringChar_zmod_n]) big).1
  have pos : 0<Nat.card (complete (ZMod p) i) := by rw [eq]; exact Nat.card_pos
  obtain ⟨w⟩ := Nat.card_pos_iff.mp pos |>.1
  have nz : ((coeff i).1:ZMod p)*(coeff i).2≠0 := (abK (ZMod p) i) ▸ neg_ne_zero.mpr big
  obtain ⟨a,b⟩ := mul_ne_zero_iff.mp nz; rcases w with ⟨⟨u,v⟩,e⟩|⟨w,h⟩
  · obtain ⟨z⟩ := lift _ _ u v e (smooth _ a b two u v e); exact ⟨Sum.inl z⟩
  · apply reciprocal; apply lift _ _ 0 w (by simpa using h)
    exact Or.inl (mul_ne_zero two (fun hw => a (by simpa [hw] using h.symm)))
end SeventeenCovers
open SeventeenCovers WeierstrassCurve WeierstrassCurve.Affine
attribute [local instance] p5 p17 p3

/-- **Equal good-prime point counts for three quartics in the seventeen-descent.**
The three equations v²=68u⁴−1, v²=34u⁴−2, v²=2−34u⁴ have the form v²=au⁴+b with ab=−68.
The map (X,Y)=(au²,auv) lands on E′: Y²=X³−68X. The reciprocal chart is w²=a+bs⁴,
s=1/u and w=v/u². Over a finite field of odd characteristic other than 17, write q for its
order and χ for its quadratic character. A point with X≠0 has 1+χ(X/a) preimages; (0,0) has
1+χ(b), and infinity has 1+χ(a). Each complete quartic has exactly |E′(𝔽q)| points;
its affine count is q−a_q−χ(a), where a_q=q+1−|E′(𝔽q)|. At q=5 the complete counts are
2,2,2 and the affine counts are 2,0,0. The equality follows by counting w²=X²−68, not by
assuming that the curves have the same zeta function.
At 17 the three right sides at u=0 have simple square roots 4,7,6 modulo 17. At 2 use the
reciprocal chart for a=68 at s=4, giving −188=4·(−47); for a=34,−34 take u=19,29,
giving 64·69233 and 64·(−375743). The three odd factors are 1 modulo 8. At the remaining
primes a smooth residue point lifts; the count already ensures that a residue point exists.
There are real points. Assume Milne’s rank-zero input for y²=x³+17x and the dual two-isogeny
from E′ to that curve, whose kernel is killed by two. E′ has 4 and 2 points modulo 3 and 5;
its rational points are infinity and (0,0). Neither exceptional fiber has a rational point on
any of the three quartics. Each acquires a point at u=0 over ℚ(√b), of degree two.

Source: J. S. Milne, *Elliptic Curves* (2006),
[IV, §8, Propositions 8.1–8.2 and Remark 8.4, pp. 143–146](https://www.jmilne.org/math/Books/ectext6.pdf#page=151).
The fiber cardinalities and the least point degrees are deduced here. -/
public theorem equal_good_prime_point_counts_for_three_quartics_in_the_seventeen_descent :
    (∀ i : Fin 3,let a := (coeff i).1; let b := (coeff i).2
      a*b= -68 ∧ (∀ (K : Type) [Field K] [Fintype K] [DecidableEq K],
        ringChar K≠2 → (68:K)≠0 →
        Nat.card (complete K i)=Nat.card (W⁄K).Point ∧
        (Nat.card (affine K a b):ℤ)=Nat.card (W⁄K).Point-1-quadraticChar K a ∧
        (∀ u v : K,v^2=a*u^4+b → (a*u*v)^2=(a*u^2)^3-68*(a*u^2)) ∧
        (∀ X Y : K,X≠0 → Y^2=X^3-68*X →
          (Nat.card {w : affine K a b // a*w.val.1^2=X ∧ a*w.val.1*w.val.2=Y}:ℤ)=
          1+quadraticChar K (X/a)) ∧
        (Nat.card (roots (a:K)):ℤ)=1+quadraticChar K a ∧
        (Nat.card (roots (b:K)):ℤ)=1+quadraticChar K b) ∧
      Nat.card (affine (ZMod 5) a b)=(![2,0,0] : Fin 3 → ℕ) i ∧ Nat.card (complete (ZMod 5) i)=2 ∧
      Nonempty (complete ℝ i) ∧ Nonempty (complete ℚ_[2] i) ∧ Nonempty (complete ℚ_[17] i) ∧
      (∀ (p : ℕ) [Fact p.Prime], Lifting p → Nonempty (complete ℚ_[p] i)) ∧
      ∃ (K : Type) (_ : Field K) (_ : Algebra ℚ K),Module.finrank ℚ K=2 ∧ Nonempty (complete K i)) ∧
    Nat.card (W⁄(ZMod 3)).Point=4 ∧ Nat.card (W⁄(ZMod 5)).Point=2 ∧
    ((∀ x : source.toAffine.Point,IsOfFinAddOrder x) → ∀ φ : (W⁄ℚ).Point →+ source.toAffine.Point,
      (∀ x,φ x=0 → 2 • x=0) →
      (∃ h : (W⁄ℚ).Nonsingular 0 0,∀ x : (W⁄ℚ).Point,x=0 ∨ x=Point.some 0 0 h) ∧
      ∀ i : Fin 3,IsEmpty (complete ℚ i)) := by
  refine ⟨?_,n3,n5,?_⟩
  · intro i; refine ⟨ab i,?_,(finiteFive i).1,(finiteFive i).2,realPt i,dyadic i,atSeventeen i,
      fun p [_] h => everywhere i p h,leastDegree i⟩
    intro K _ _ _ odd good; have e := abK K i; have nz := mul_ne_zero_iff.mp
      (show ((coeff i).1:K)*(coeff i).2≠0 from e ▸ neg_ne_zero.mpr good)
    refine ⟨(mainCount i odd good).1,(mainCount i odd good).2,?_,?_,sqrtCount odd _,sqrtCount odd _⟩
    · intro u v h; linear_combination ((coeff i).1:K)^2*u^2*h+((coeff i).1:K)*u^2*e
    · intro X Y nx h
      rw [Nat.card_congr (sqFiber nz.1 nx (by rw [e]; linear_combination h)),sqrtCount odd]
  · intro rankZero φ ker; have tor := transfer rankZero φ ker
    exact ⟨⟨zeroPoint,fun x => onlyTwo x (tor x)⟩,fun i => noPoint i tor⟩

end MetaMathlibExt
