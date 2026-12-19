/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
public import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Tactic

namespace MetaMathlibExt
namespace SectionSix
open Polynomial
noncomputable section
public abbrev Poly := ℚ[X]
/-- The elliptic K3 model, with base coordinate t. -/
public def model (b t : ℚ) : WeierstrassCurve ℚ := ⟨0,t,0,2*b*t^3*(t-1),b^2*t^5*(t-1)^2⟩
/-- Abscissa of a section with the prescribed fiber intersections. -/
public def xsec (b k : ℚ) : Poly := C b*(X^2-X^3)*(1+C k*X)
private def D : Poly := X^3*(X-1)
private def f (b k : ℚ) : Poly := C (-k^3)*X^4+C (k^3-3*k^2)*X^3+C (3*(k^2-k))*X^2+
  C (3*k-1+k^2/b)*X+1
/-- The polynomial equation for the ordinate with this abscissa. -/
public def Section (b k : ℚ) (y : Poly) := let x := xsec b k
  y^2=x^3+X*x^2+2*C b*X^3*(X-1)*x+C b^2*X^5*(X-1)^2
private lemma factor (b k : ℚ) (nz : b ≠ 0) : ∀ y, Section b k y
    ↔ y ^ 2 = D ^ 2 * (C (b ^ 3) * f b k) := by
  intro y; dsimp only [Section]; apply Iff.of_eq; congr 1; apply Polynomial.funext; intro t
  simp [xsec,D,f,eval_ofNat]; field_simp [nz]; ring
private lemma peel (a : ℚ) (y q : Poly)
    (h : y ^ 2 = (X - C a) ^ 2 * q) : ∃ u : Poly, y = (X - C a) * u ∧ u ^ 2 = q := by
  have ev := congrArg (eval a) h
  simp only [eval_pow,eval_mul,eval_sub,eval_X,eval_C,sub_self,zero_pow (by decide : 2≠0),
    zero_mul] at ev
  have div := (dvd_iff_isRoot).mpr (sq_eq_zero_iff.mp ev); obtain ⟨u,e⟩ := div
  rw [e,mul_pow] at h; exact ⟨u,e,mul_left_cancel₀ (pow_ne_zero _ (X_sub_C_ne_zero _)) h⟩
private lemma normalize (b k : ℚ) (nb : b ≠ 0) (y : Poly) (sec : Section b k y) : ∃ z : Poly,
    z^2=f b k ∧ z.eval 0=1 := by
  let v := C (b^3)*f b k
  have h := (factor b k nb y).mp sec
  have z1 : y^2=(X-C 0)^2*(X^2*(X^2*((X-1)^2*v))) := by
    simp only [map_zero,sub_zero]; rw [h]; dsimp [v,D]; ring
  obtain ⟨y1,_,h1⟩ := peel 0 y _ z1
  obtain ⟨y2,_,h2⟩ := peel 0 y1 (X^2*((X-1)^2*v)) (by simpa using h1)
  obtain ⟨y3,_,h3⟩ := peel 0 y2 ((X-1)^2*v) (by simpa using h2)
  obtain ⟨u,_,hu⟩ := peel 1 y3 v (by simpa using h3)
  let c := u.eval 0; have c2 : c^2=b^3 := by have e := congrArg (eval 0) hu; simpa [v,f,c] using e
  have nc : c≠0 := fun e => (pow_ne_zero 3 nb) (by rw [←c2,e]; norm_num)
  refine ⟨C c⁻¹*u,?_,by simp [c,nc]⟩
  rw [mul_pow,hu,←map_pow,inv_pow]; dsimp [v]
  rw [←c2,←mul_assoc,←map_mul,inv_mul_cancel₀ (pow_ne_zero _ nc),map_one,one_mul]
private lemma coefficients (b k : ℚ) (z : Poly) (hz : z ^ 2 = f b k) (h0 : z.eval 0 = 1) :
    ∃ h l : ℚ,2*h=3*k-1+k^2/b ∧ h^2+2*l=3*(k^2-k) ∧ 2*h*l=k^3-3*k^2 ∧ l^2= -k^3 := by
  have bound : (f b k).natDegree≤4 := by unfold f; compute_degree
  rw [←hz,natDegree_pow] at bound
  let h := z.coeff 1; let l := z.coeff 2
  have rep : z=C 1+C h*X+C l*X^2 := by
    have e := z.as_sum_range_C_mul_X_pow' (n:=3) (by omega)
    have c0 : z.coeff 0=1 := by exact (coeff_zero_eq_eval_zero z).trans h0
    simpa only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,pow_one,pow_zero,mul_one,
      c0,h,l] using e
  have v (t : ℚ) : (1+h*t+l*t^2)^2= -k^3*t^4+(k^3-3*k^2)*t^3+3*(k^2-k)*t^2+(3*k-1+k^2/b)*t+1 := by
    have e := congrArg (eval t) hz; rw [rep] at e; simpa [f] using e
  refine ⟨h,l,?_,?_,?_,?_⟩
  · linear_combination (8*v 1-8*v (-1)-v 2+v (-2))/12
  · linear_combination (16*v 1+16*v (-1)-v 2-v (-2))/24
  · linear_combination (v 2-v (-2)-2*v 1+2*v (-1))/12
  · linear_combination (v 2+v (-2)-4*v 1-4*v (-1))/24
private lemma solve {b k h l : ℚ} (nb : b ≠ 0) (e1 : 2 * h = 3 * k - 1 + k ^ 2 / b)
    (e2 : h ^ 2 + 2 * l = 3 * (k ^ 2 - k))
    (e3 : 2 * h * l = k ^ 3 - 3 * k ^ 2) (e4 : l ^ 2 = -k ^ 3) : b = 81 / 64 ∧ k = -9 := by
  have nk : k≠0 := by
    rintro rfl; have ll : l=0 := by apply sq_eq_zero_iff.mp; simpa using e4
    rw [ll] at e2; norm_num at e1 e2; nlinarith
  let v := -l/k
  have vv : k= -v^2 := by dsimp [v]; field_simp [nk]; linear_combination e4
  have lv : l=v^3 := by calc
    l = -v*k := by dsimp [v]; field_simp
    _ = v^3 := by rw [vv]; ring
  have nv : v≠0 := fun z => nk (by rw [vv,z]; norm_num)
  rw [vv] at e1; rw [vv,lv] at e2 e3
  have hv : 2*h= -v^3-3*v := by apply mul_right_cancel₀ (pow_ne_zero 3 nv); linear_combination e3
  have fact : (v-1)^3*(v+3)=0 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 nv); linear_combination 4*e2-(2*h-v^3-3*v)*hv
  rcases mul_eq_zero.mp fact with w|w
  · obtain one : v=1 := sub_eq_zero.mp ((pow_eq_zero_iff (by decide : 3≠0)).mp w)
    rw [one] at hv e1; obtain rfl : h= -2 := by linarith
    field_simp [nb] at e1; linarith
  · have n : v= -3 := by linarith
    rw [n] at hv e1 vv; obtain rfl : h=18 := by linarith
    field_simp [nb] at e1; constructor <;> linarith
/-- One of the two ordinates of the section. -/
public def ys : Poly := C ((9/8:ℚ)^3)*(X^4-X^3)*(27*X^2-18*X-1)
private lemma existsSec : Section (81/64) (-9) ys := by
  unfold Section; apply Polynomial.funext; intro t; norm_num [ys,xsec,eval_ofNat]; ring
private lemma unique (b k : ℚ) (nb : b ≠ 0) : (∃ y, Section b k y) ↔ b = 81 / 64 ∧ k = -9 := by
  constructor
  · rintro ⟨y,hy⟩; obtain ⟨z,eq,h0⟩ := normalize b k nb y hy
    obtain ⟨h,l,t1,t2,t3,t4⟩ := coefficients b k z eq h0
    exact solve nb t1 t2 t3 t4
  · rintro ⟨rfl,rfl⟩; exact ⟨ys,existsSec⟩
end
end SectionSix
open SectionSix

/-- **A section of height nineteen twelfths on the discriminant-six family.**
For Y²=X³+tX²+2bt³(t−1)X+b²t⁵(t−1)² and b≠0, ask when X=b(t²−t³)(1+kt) has a polynomial
ordinate over ℚ. Dividing out the factor t³(t−1) and normalizing the constant coefficient
leaves a square quartic. Its square root has the form 1+ht+lt². If k≠0 then v=−l/k satisfies
(v−1)³(v+3)=0. The linear coefficient rules out v=1; the remaining solution is k=−9, b=81/64.
Its ordinates are ±(9/8)³(t⁴−t³)(27t²−18t−1). Uniqueness is for this abscissa form only.

The height formula with the component corrections at the A₂ and D₇ fibers is an input:
4−2/3−7/4=19/12. Multiplication by the root-lattice discriminant 12 gives 19. The quotient
coordinate 1+27b/16 is 3211/1024. The modular interpretation identifies this as the CM point
of discriminant −19.

Source: N. D. Elkies, *Shimura curve computations via K3 surfaces of Néron–Severi rank at
least 19*, [§3, equations (8) and (11), pp. 9–11](https://arxiv.org/pdf/0802.1301#page=10).
The section criterion and its two ordinates are proved by polynomial identities. -/
public theorem a_section_of_height_nineteen_twelfths_on_the_discriminant_six_family
    (b k : ℚ) (nb : b ≠ 0) : ((∃ y, Section b k y) ↔ b = 81 / 64 ∧ k = -9) ∧
    (∀ y,Section (81/64) (-9) y ↔ y=ys ∨ y= -ys) ∧ 4-(2/3:ℚ)-7/4=19/12 ∧
    (12:ℚ)*(19/12)=19 ∧ 1+27*(81/64:ℚ)/16=3211/1024 := by
  refine ⟨unique b k nb,?_,by norm_num,by norm_num,by norm_num⟩
  intro y; change y^2=_ ↔ _; rw [←show ys^2=_ from existsSec,sq_eq_sq_iff_eq_or_eq_neg]
end MetaMathlibExt
