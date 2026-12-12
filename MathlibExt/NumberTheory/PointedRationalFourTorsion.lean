/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.AlgebraicGeometry.EllipticCurve.VariableChange
import Mathlib.Tactic

namespace MetaMathlibExt
noncomputable section
open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.Point

/-- A rational equation with its distinguished affine point at the origin. -/
@[expose] public def rationalFourFamily (b : ℚ) : WeierstrassCurve ℚ := ⟨1,-b,-b,0,0⟩

private lemma disc (b : ℚ) : (rationalFourFamily b).Δ = b^4*(1+16*b) := by
  simp only [rationalFourFamily,Δ,b₂,b₄,b₆,b₈]; ring
private lemma smooth {b : ℚ} (hb : b ≠ 0) (hd : 1 + 16 * b ≠ 0) :
    (rationalFourFamily b).IsElliptic :=
  ⟨isUnit_iff_ne_zero.mpr (disc b ▸ mul_ne_zero (pow_ne_zero _ hb) hd)⟩
private lemma origin {b : ℚ} (hb : b ≠ 0) : (rationalFourFamily b).toAffine.Nonsingular 0 0 := by
  rw [nonsingular_iff]; simp [rationalFourFamily,Ne.symm hb]
private lemma fixedY {W : WeierstrassCurve ℚ} {x y : ℚ} (h : W.toAffine.Nonsingular x y) :
    (2:ℕ) • some x y h = 0 ↔ 2*y + W.a₁*x + W.a₃ = 0 := by
  rw [two_nsmul,add_eq_zero_iff_eq_neg,neg_some,some.injEq]
  simp only [true_and,negY]; constructor <;> intro e <;> linarith

private lemma familyOrder {b : ℚ} (hb : b ≠ 0) : addOrderOf (some 0 0 (origin hb)) = 4 := by
  let P := some 0 0 (origin hb)
  have nv : (0:ℚ) ≠ (rationalFourFamily b).toAffine.negY 0 0 := by
    simpa [negY,rationalFourFamily] using Ne.symm hb
  have d : (2:ℕ) • P ≠ 0 := fun e ↦ hb (by simpa [rationalFourFamily] using (fixedY _).mp e)
  apply addOrderOf_eq_prime_pow (p := 2) (n := 1) (by exact d)
  change (2*2:ℕ) • P=0; rw [mul_nsmul,two_nsmul P]; dsimp [P]
  rw [add_some (not_and.mpr (fun _ ↦ nv)),fixedY]
  rw [slope_of_Y_ne rfl nv]; simp [addY,addX,negY,rationalFourFamily]

/-- A pointed rational equivalence carrying the origin on the parameter curve to the given point. -/
public def fourPointedChange (W : WeierstrassCurve ℚ) (x y b : ℚ) : Prop :=
  ∃ C : VariableChange ℚ, C • W = rationalFourFamily b ∧ C.r = x ∧ C.t = y

private lemma normalized {W : WeierstrassCurve ℚ} [W.IsElliptic] {x y : ℚ}
    (ns : W.toAffine.Nonsingular x y) (ord : addOrderOf (some x y ns) = 4) :
    ∃! b, b ≠ 0 ∧ 1 + 16 * b ≠ 0 ∧ fourPointedChange W x y b := by
  let P := some x y ns
  have d2 : (2:ℕ) • P ≠ 0 := fun e ↦
    (by decide : ¬4∣2) (ord ▸ addOrderOf_dvd_iff_nsmul_eq_zero.mpr e)
  have d4 : (2:ℕ) • ((2:ℕ) • P)=0 := by rw [← mul_nsmul,← addOrderOf_dvd_iff_nsmul_eq_zero,ord]
  let V := 2*y+W.a₁*x+W.a₃
  have v0 : V≠0 := fun h ↦ d2 ((fixedY ns).mpr h)
  have nv : y≠W.toAffine.negY x y := by intro h; apply v0; dsimp [V]; dsimp [negY] at h; linarith
  let m := W.toAffine.slope x x y y; let A := W.a₁+2*m; let B := W.a₂-m*W.a₁+3*x-m^2
  have tangent : m*V=3*x^2+2*W.a₂*x+W.a₄-W.a₁*y := by
    dsimp only [m]; rw [slope_of_Y_ne rfl nv]
    rw [show y-W.toAffine.negY x y=V by dsimp [V,negY]; ring]; exact div_mul_cancel₀ _ v0
  have rel : A*B=V := by
    rw [two_nsmul P] at d4; dsimp [P] at d4; rw [add_some (not_and.mpr fun _ ↦ nv),fixedY] at d4
    dsimp only [addY,negY,negAddY,addX] at d4; dsimp [A,B,V,m]; linear_combination d4
  have an : A≠0 := fun h ↦ v0 (by rw [← rel,h,zero_mul])
  have bn : B≠0 := fun h ↦ v0 (by rw [← rel,h,mul_zero])
  let b := -B / A^2
  let C : VariableChange ℚ := ⟨Units.mk0 A an,x,m,y⟩
  have eW : C • W = rationalFourFamily b := by
    have we := (equation_iff ..).mp ns.1
    ext
    · change A⁻¹ * A=1; exact inv_mul_cancel₀ an
    · change A⁻¹^2 * B= -b; dsimp [b]; ring
    · change A⁻¹^3*(W.a₃+x*W.a₁+2*y)= -b
      rw [show W.a₃+x*W.a₁+2*y=V by dsimp [V]; ring,← rel]; dsimp [b]; field_simp [an]
    · change A⁻¹^4*_=0; apply mul_eq_zero_of_right; dsimp [C]; dsimp [V] at tangent
      linear_combination -tangent
    · change A⁻¹^6*_=0; apply mul_eq_zero_of_right; dsimp [C]; linear_combination -we
  have db : (rationalFourFamily b).Δ ≠ 0 := by
    rw [← eW,variableChange_Δ]
    exact mul_ne_zero (pow_ne_zero _ (Units.ne_zero _)) (isUnit_iff_ne_zero.mp W.isUnit_Δ)
  rw [disc] at db
  refine ⟨b,⟨div_ne_zero (neg_ne_zero.mpr bn) (pow_ne_zero _ an),right_ne_zero_of_mul db,
    ⟨C,eW,rfl,rfl⟩⟩,?_⟩
  rintro c ⟨_,_,D,E,hr,ht⟩
  have eq1 := congrArg a₁ E; have eq2 := congrArg a₂ E; have eq4 := congrArg a₄ E
  simp only [variableChange_a₁,variableChange_a₂,variableChange_a₄,rationalFourFamily,hr,ht]
    at eq1 eq2 eq4
  have e4 := (mul_eq_zero.mp eq4).resolve_left (pow_ne_zero _ (Units.ne_zero _))
  have sm : D.s = m := by apply mul_right_cancel₀ v0; dsimp [V] at *; linear_combination -e4-tangent
  rw [sm] at eq1 eq2
  rw [Units.val_inv_eq_inv_val] at eq1 eq2
  have ua : (D.u:ℚ)=A := by change (D.u:ℚ)⁻¹*A=1 at eq1; field_simp at eq1; linarith
  change (D.u:ℚ)⁻¹^2 * B= -c at eq2; rw [ua] at eq2
  calc c = -(A⁻¹^2*B) := by linarith
       _ = b := by dsimp [b]; rw [div_eq_mul_inv,inv_pow]; ring

/-- **A rational parameter for elliptic curves with a chosen point of order four.**
Let $E_b:y^2+xy-by=x^3-bx^2$, with discriminant $b^4(1+16b)$; for $b\ne0$, $1+16b\ne0$ the origin
has order four. Every rational elliptic curve with a rational point of order four is isomorphic to a
unique $E_b$ by a change of variables taking that point to the origin. Forgetting the point still
leaves infinitely many different j-invariants. The curve y²=x³+4x, with the point (2,4), has
parameter −1/8.

Source: J. S. Milne, *Elliptic Curves*, second edition, V, Variants 2.8, pp. 188–189,
<https://www.jmilne.org/math/Books/EC2.pdf#page=193>, states infinitude for order four.
The example is listed in II, Exercise 5.13, p. 69. The explicit normal form is derived here. -/
public theorem pointed_rational_four_torsion_parameter :
    (∀ b : ℚ, (rationalFourFamily b).Δ = b ^ 4 * (1 + 16 * b)) ∧
    (∀ b : ℚ, b ≠ 0 → 1 + 16 * b ≠ 0 →
      ∃ h : (rationalFourFamily b).toAffine.Nonsingular 0 0, addOrderOf (some 0 0 h) = 4) ∧
    (∀ (W : WeierstrassCurve ℚ) [W.IsElliptic] (x y : ℚ) (h : W.toAffine.Nonsingular x y),
      addOrderOf (some x y h) = 4 → ∃! b, b ≠ 0 ∧ 1 + 16 * b ≠ 0 ∧ fourPointedChange W x y b) ∧
    fourPointedChange ⟨0,0,0,4,0⟩ 2 4 (-1/8) ∧
    Set.Infinite {j : ℚ | ∃ (b : ℚ) (h : (rationalFourFamily b).IsElliptic),
      @WeierstrassCurve.j _ _ (rationalFourFamily b) h = j} := by
  refine ⟨disc,fun b hb _ ↦ ⟨origin hb,familyOrder hb⟩,fun W _ x y h ↦ normalized h,?_,?_⟩
  · refine ⟨⟨Units.mk0 4 (by norm_num),2,2,4⟩,?_,rfl,rfl⟩; ext <;> norm_num [rationalFourFamily,
      variableChange_a₁,variableChange_a₂,variableChange_a₃,variableChange_a₄,variableChange_a₆]
  · intro finite
    obtain ⟨M,hM⟩ := finite.bddAbove
    obtain ⟨n,hn⟩ := exists_nat_gt M
    let b : ℚ := n+1
    have b0 : 0<b := by dsimp [b]; positivity
    let goodFourParam := smooth b0.ne' (by positivity : (0:ℚ)<1+16*b).ne'
    have jv : (rationalFourFamily b).j=(1+16*b+16*b^2)^3/(b^4*(1+16*b)) := by
      rw [j,Units.val_inv_eq_inv_val,coe_Δ',disc]
      have H : (rationalFourFamily b).c₄=1+16*b+16*b^2 := by
        simp [rationalFourFamily,c₄,b₂,b₄]; ring
      rw [H]; ring
    have upper := hM (show (rationalFourFamily b).j ∈ _ from ⟨b,goodFourParam,rfl⟩)
    rw [jv,div_le_iff₀ (by positivity : 0 < b^4*(1+16*b))] at upper
    have low : b * (b^4*(1+16*b)) < (1+16*b+16*b^2)^3 := by
      rw [← sub_pos]; ring_nf; positivity
    nlinarith [show 0 < (b-M)*(b^4*(1+16*b)) from mul_pos (by dsimp [b]; linarith) (by positivity)]

end
end MetaMathlibExt
