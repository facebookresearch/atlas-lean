/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
import Mathlib.Tactic

namespace MetaMathlibExt
namespace ShimuraFourteen
open Polynomial
noncomputable section
public abbrev Poly := ℚ[X]
private def res0 : Poly :=
  2251875390625 + 4323678782500*X + (-1476841652352)*X^2 + (-3967389600768)*X^3
private lemma res0Deg : res0.natDegree=3 := by unfold res0; compute_degree!
private lemma res0Lead : res0.coeff 3=(-3967389600768:ℚ) := by
  norm_num [res0,coeff_add,coeff_mul_X_pow,coeff_mul_X,coeff_X_pow,coeff_C,coeff_X,coeff_neg]
private def res1 : Poly :=
  4323678782500 + (-2953683304704)*X + (-11902168802304)*X^2
private lemma res1Deg : res1.natDegree=2 := by unfold res1; compute_degree!
private lemma res1Lead : res1.coeff 2=(-11902168802304:ℚ) := by
  norm_num [res1,coeff_add,coeff_mul_X_pow,coeff_mul_X,coeff_X_pow,coeff_C,coeff_X,coeff_neg]
private def res2 : Poly :=
  84105529375 + 121900377456*X
private lemma res2Deg : res2.natDegree=1 := by unfold res2; compute_degree!
private lemma res2Lead : res2.coeff 1=121900377456 := by
  norm_num [res2,coeff_add,coeff_mul_X_pow,coeff_mul_X,coeff_X_pow,coeff_C,coeff_X,coeff_neg]
private def res3 : Poly :=
  1
private lemma res3Deg : res3.natDegree=0 := by unfold res3; compute_degree!
private lemma res3Lead : res3.coeff 0=1 := by
  norm_num [res3,coeff_add,coeff_mul_X_pow,coeff_mul_X,coeff_X_pow,coeff_C,coeff_X,coeff_neg]
private lemma resR2 : res2.resultant res3 1 0=1 := by
  rw [Polynomial.resultant_zero_right_deg,res3Lead]; norm_num
private def resQ1 : Poly := C (2111304401348076/48945681062161:ℚ) + C (-683090496/6996119:ℚ)*X
private lemma resR1 : res1.resultant res2 2 1=10338355568990066626931630400000000 := by
  have h : res1=C (34053028356330183681250000/48945681062161:ℚ)*res3+res2*resQ1 := by
    apply Polynomial.funext; intro x; norm_num [res1,res2,resQ1,res3,eval_ofNat]; ring
  have qd0 : resQ1.natDegree≤1 := by unfold resQ1; compute_degree
  have qd : resQ1.natDegree+1≤2 := by omega
  rw [h,Polynomial.resultant_add_mul_left _ _ _ _ _ qd (le_of_eq res2Deg),
    Polynomial.resultant_C_mul_left]
  rw [show 2=0+2 by decide,Polynomial.resultant_add_left_deg _ _ _ _ _ (le_of_eq res3Deg),
    res2Lead,Polynomial.resultant_comm res3 res2 0 1,resR2]; norm_num
private def resQ0 : Poly := C (1081/26136:ℚ) + C (1/3:ℚ)*X
private lemma resR0 : res0.resultant res1 3
    2=889758748468017274067153321366624429118434840699889254400000000 := by
  have h : res0=C (1331/54:ℚ)*res2+res1*resQ0 := by
    apply Polynomial.funext; intro x; norm_num [res0,res1,resQ0,res2,eval_ofNat]; ring
  have qd0 : resQ0.natDegree≤1 := by unfold resQ0; compute_degree
  have qd : resQ0.natDegree+2≤3 := by omega
  rw [h,Polynomial.resultant_add_mul_left _ _ _ _ _ qd (le_of_eq res1Deg),
    Polynomial.resultant_C_mul_left]
  rw [show 3=1+2 by decide,Polynomial.resultant_add_left_deg _ _ _ _ _ (le_of_eq res2Deg),
    res1Lead,Polynomial.resultant_comm res2 res1 1 2,resR1]; norm_num
private lemma resDer : res0.derivative=res1 := by
  simp [res0,res1,derivative_add,derivative_mul,derivative_pow,derivative_ofNat,map_ofNat]; ring
private lemma resDisc : res0.discr=224268054817651235453961257683889221067980800000000 := by
  have pos : 0<res0.degree := Polynomial.natDegree_pos_iff_degree_pos.mp (by rw [res0Deg]; decide)
  have h := Polynomial.resultant_deriv pos
  rw [res0Deg,resDer,show 3-1=2 by decide,resR0,Polynomial.leadingCoeff,res0Deg,res0Lead] at h
  norm_num at h ⊢; linarith
private lemma resSep : res0.Separable := by
  change IsCoprime res0 res0.derivative
  by_contra h; have z := Polynomial.resultant_eq_zero_iff.mpr ⟨Or.inl (fun e => by
      have h := res0Deg; rw [e] at h; simp at h),h⟩
  change res0.resultant res0.derivative res0.natDegree res0.derivative.natDegree=0 at z
  rw [res0Deg,resDer,res1Deg,resR0] at z; norm_num at z
private lemma ordFactor (a : ℚ)
    (n : ℕ) (p q : Poly) (e : p = q * (X - C a) ^ n) (nz : q.eval a ≠ 0) :
    p.rootMultiplicity a=n := by
  have h : q≠0 := fun z => nz (by simp [z])
  rw [e,rootMultiplicity_mul_X_sub_C_pow h,rootMultiplicity_eq_zero nz,zero_add]
/-- The rational parameter on the double cover. -/
public def r : ℚ := -35/44
/-- The covering coordinate on the common quotient. -/
public def cover (h : ℚ) := h^2/(2*h+1)
private def A (h t : Poly) := (h+1)^2*t^2+(3*h^4+4*h^3+2*h^2)*t+h^6
private def B (h t : Poly) := 2*(h+1)^2*((2*h^2+2*h+1)*t+h^4)*(t-2*h-1)*t^2
private def D (h t : Poly) := (h+1)^4*(t-2*h-1)^2*(t+h^2)*t^4
/-- The elliptic K3 equation at parameter r. -/
public def W : WeierstrassCurve Poly := ⟨0,A (C r) X,0,B (C r) X,D (C r) X⟩
/-- The abscissa of the section at the special parameter. -/
public def x : Poly := C (81/(25*22^5):ℚ)*X*(22*X+13)*(527076*X^2+760364*X+275625)
/-- An ordinate of the section at the special parameter. -/
public def y : Poly := C (729/54875873536000:ℚ)*X*(22*X+13)*
  (67347662976*X^4+165632578848*X^3+145698442076*X^2
      +53288427500*X+6565234375)
private def rhs := x^3+W.a₂*x^2+W.a₄*x+W.a₆
private lemma on : y^2=rhs := by
  apply Polynomial.funext; intro t; norm_num [rhs,W,A,B,D,x,y,r,eval_ofNat]; ring
private lemma disc : W.Δ=C (531441/373119734842395527514947584:ℚ)*X^7*(22*X+13)^4*res0 := by
  apply Polynomial.funext; intro t
  norm_num [WeierstrassCurve.Δ,WeierstrassCurve.b₂,WeierstrassCurve.b₄,WeierstrassCurve.b₆,
    WeierstrassCurve.b₈,W,A,B,D,r,res0,eval_ofNat]; ring
private def u : ℚ := -13/22
private lemma d0 : W.Δ.rootMultiplicity 0=7 := by
  apply ordFactor 0 7 _ (C (531441/373119734842395527514947584:ℚ)*(22*X+13)^4*res0)
  · rw [disc]; simp only [map_zero,sub_zero]; ring
  · norm_num [res0,eval_ofNat]
private lemma d1 : W.Δ.rootMultiplicity u=4 := by
  apply ordFactor u 4 _ (C (531441/373119734842395527514947584:ℚ)*X^7*22^4*res0)
  · rw [disc]; apply Polynomial.funext; intro t; norm_num [u,eval_ofNat]; ring
  · norm_num [u,res0,eval_ofNat]
private lemma inf : 24-W.Δ.natDegree=10 := by
  rw [disc]; have z : (C (531441/373119734842395527514947584:ℚ):Poly)≠0 := by norm_num
  have t : (22*X+13:Poly).natDegree=1 := by compute_degree!
  have nz : (22*X+13:Poly)≠0 := fun e => by rw [e] at t; simp at t
  have nr : res0≠0 := fun e => by have h := res0Deg; rw [e] at h; simp at h
  rw [natDegree_mul (mul_ne_zero (mul_ne_zero z (pow_ne_zero _ X_ne_zero))
    (pow_ne_zero _ nz)) nr,natDegree_mul (mul_ne_zero z (pow_ne_zero _ X_ne_zero))
      (pow_ne_zero _ nz),natDegree_mul z (pow_ne_zero _ X_ne_zero),natDegree_C,natDegree_pow,
        natDegree_X,natDegree_pow,t,res0Deg]
private def rest : Poly :=
    C (729/54875873536000:ℚ)*(67347662976*X^4+165632578848*X^3+145698442076*X^2
      +53288427500*X+6565234375)
private lemma yz : y.rootMultiplicity 0=1 ∧ y.rootMultiplicity u=1 := by
  constructor
  · apply ordFactor 0 1 _ ((22*X+13)*rest)
    · unfold y rest; simp only [map_zero,sub_zero,pow_one]; ring
    · norm_num [rest,eval_ofNat]
  · apply ordFactor u 1 _ (22*X*rest)
    · apply Polynomial.funext; intro t; norm_num [y,rest,u,eval_ofNat]; ring
    · norm_num [u,rest,eval_ofNat]
private lemma fibers (h : ℚ)
    (n : 2 * h + 1 ≠ 0) : cover h = -1225 / 1144 ↔ h = -35 / 44 ∨ h = -35 / 26 := by
  unfold cover; rw [div_eq_iff n]; constructor
  · intro k; have eq : (h+35/44)*(h+35/26)=0 := by linear_combination k
    rcases mul_eq_zero.mp eq with eq|eq
    · left; linarith
    · right; linarith
  · rintro (rfl|rfl) <;> norm_num
end
end ShimuraFourteen
open ShimuraFourteen Polynomial

/-- **An explicit section at the discriminant-minus-sixty-seven point of level fourteen.**
Write h=−35/44 and Y²=X³+AX²+BX+C, where A=(h+1)²t²+(3h⁴+4h³+2h²)t+h⁶,
B=2(h+1)²((2h²+2h+1)t+h⁴)(t−2h−1)t² and C=(h+1)⁴(t−2h−1)²(t+h²)t⁴.
The abscissa 81t(22t+13)(527076t²+760364t+275625)/(25·22⁵) has exactly two polynomial
ordinates. One is 729t(22t+13) times the quartic
67347662976t⁴+165632578848t³+145698442076t²+53288427500t+6565234375, divided by
54875873536000. Both vanish simply at 0 and −13/22. The discriminant orders at 0, −13/22
and infinity are 7,4,10; the remaining cubic has simple roots. With the component corrections
from the height formula as input, the height is 4−3/4−6/7=67/28, giving discriminant 67.

The two lifts of s=−1225/1144 under s=h²/(2h+1) are −35/44 and −35/26, exchanged by
h↦−h/(2h+1). The coordinate −s/(s+1) is −1225/81. The CM interpretation is the modular input.

Source: N. D. Elkies, *Shimura curve computations via K3 surfaces of Néron–Severi rank at
least 19*, [§4, equation (13), p. 12](https://arxiv.org/pdf/0802.1301#page=12), gives the
specialization and abscissa. The ordinate and fiber checks follow from the equation. -/
public theorem
    a_rational_section_at_the_minus_sixty_seven_point_on_the_shimura_curve_of_level_fourteen :
    (∀ v : Poly,v^2=x^3+W.a₂*x^2+W.a₄*x+W.a₆ ↔ v=y ∨ v= -y) ∧
    y.rootMultiplicity 0=1 ∧ y.rootMultiplicity (-13/22)=1 ∧ W.Δ.rootMultiplicity 0=7 ∧
    W.Δ.rootMultiplicity (-13/22)=4 ∧ 24-W.Δ.natDegree=10 ∧
    (∃ q : Poly,q.natDegree=3 ∧ q.Separable ∧ W.Δ=C
      (531441/373119734842395527514947584:ℚ)*X^7*(22*X+13)^4*q) ∧
    (∀ h : ℚ,2*h+1≠0 → (cover h= -1225/1144 ↔ h= -35/44 ∨ h= -35/26)) ∧
    -r/(2*r+1)= -35/26 ∧ -(cover r)/(cover r+1)= -1225/81 ∧ 4-(3/4:ℚ)-6/7=67/28 ∧
      (28:ℚ)*(67/28)=67 :=
  ⟨fun v => by change v^2=rhs ↔ _; rw [←on,sq_eq_sq_iff_eq_or_eq_neg],yz.1,yz.2,d0,d1,inf,
    ⟨res0,res0Deg,resSep,disc⟩,fibers,by decide +kernel,by decide +kernel,by norm_num,by norm_num⟩
end MetaMathlibExt
