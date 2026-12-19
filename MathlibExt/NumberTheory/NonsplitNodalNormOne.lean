/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import all MathlibExt.AlgebraicGeometry.EllipticCurve.NodalTorsion
import Mathlib.Tactic

/-!
# Descent of the multiplicative parameter on a nonsplit node

Over the field of the two tangent directions the standard nodal parameter is multiplicative.
On ground-field points conjugation inverts it. Conversely its Cayley inverse is fixed
by conjugation, so the slope and the point reconstructed from it are ground-field rational.
-/

namespace MetaMathlibExt
open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.Point QuadraticAlgebra
noncomputable section

/-- **The nonsplit nodal Weierstrass point group is the quadratic norm-one group.**
For $y^2=x^3+ax^2$ with $a$ a nonsquare in a field of characteristic not $2$, the map sending the
point at infinity to $1$ and $(x,y)$ to $(y-\sqrt a\,x)/(y+\sqrt a\,x)$, the ratio of the two
tangent lines at the node, is a group isomorphism from the nonsingular points onto the elements of
norm one in $k(\sqrt a)$. The argument works over any field of characteristic different from two
with nonsquare parameter, in particular over odd prime fields.

Source: Andrew V. Sutherland, MIT 18.783 *Elliptic Curves*, Spring 2019, Lecture 25,
§25.7, Case 2, pp. 11–12, <https://math.mit.edu/classes/18.783/2019/LectureNotes25.pdf#page=11>.
The descent and inverse for the norm-one character are derived here. The multiplicativity of the
tangent character is taken as known. -/
public theorem nonsplit_nodal_weierstrass_group_equiv_quadratic_norm_one {k : Type*} [Field k]
    [DecidableEq k] (a : k) (hn : ¬ IsSquare a) (h2 : (2 : k) ≠ 0) :
    let W : WeierstrassCurve k := ⟨0, a, 0, 0, 0⟩
    let E := QuadraticAlgebra k a 0
    ∃ e : Multiplicative W.toAffine.Point ≃* unitary E, ∀ x y : k, ∀ h : W.toAffine.Nonsingular x y,
      let z : E := e (Multiplicative.ofAdd (Point.some x y h))
      z * (QuadraticAlgebra.C y + QuadraticAlgebra.omega * QuadraticAlgebra.C x) =
        QuadraticAlgebra.C y - QuadraticAlgebra.omega * QuadraticAlgebra.C x := by
  classical
  let nodalNonSquareFact : Fact (¬IsSquare a) := ⟨hn⟩
  let E := QuadraticAlgebra k a 0
  let W : WeierstrassCurve k := ⟨0,a,0,0,0⟩
  let V := W.baseChange E
  let θ : E := QuadraticAlgebra.omega
  let ι := algebraMap k E
  have th2 : θ^2=ι a := by rw [pow_two]; apply QuadraticAlgebra.ext <;>
      simp only [E,θ,ι,re_mul,im_mul,QuadraticAlgebra.omega,algebraMap_re,algebraMap_im] <;> ring
  have θstar : star θ= -θ := by ext <;> dsimp [θ,E,QuadraticAlgebra.omega]; ring
  have θnz : θ ≠ 0 := by intro e; have h := congrArg QuadraticAlgebra.im e; exact one_ne_zero h
  have never (r : k) : ι r ≠ θ ∧ ι r ≠ -θ := by
    constructor <;> intro e <;> have H := congrArg QuadraticAlgebra.im e
    · exact zero_ne_one (H : (0:k)=1)
    · exact one_ne_zero (neg_eq_zero.mp (show -(1:k)=0 from H.symm))
  have hd : NodalTorsion.NodalFrame V 0 0 θ := by
    constructor <;> simp [V,W,WeierstrassCurve.baseChange,WeierstrassCurve.map,th2,ι]
  let lift := Point.baseChange (W':=W.toAffine) k E
  let b : W.toAffine.Point →+ V.toAffine.Point := lift
  have bp {x y : k} (h : W.toAffine.Nonsingular x y) :
      ∃ H : V.toAffine.Nonsingular (ι x) (ι y), b (.some x y h)=.some _ _ H := by
    have H : V.toAffine.Nonsingular (ι x) (ι y) :=
      (W.toAffine.map_nonsingular ι.injective x y).mpr h
    exact ⟨H,rfl⟩
  let χ (P : W.toAffine.Point) := NodalTorsion.tc V 0 0 θ (b P)
  have mult (P Q) : χ (P+Q)=χ P*χ Q := by simp [χ,NodalTorsion.tc_add hd]
  have atO : χ 0=1 := by simp [χ,NodalTorsion.tc_zero]
  have xv {x y : k} (h : W.toAffine.Nonsingular x y) : x≠0 := by
    rintro rfl; have H := (equation_iff ..).mp h.1
    have yz : y=0 := by simpa [W] using H
    subst y; simp [W] at h
  have eqn {x y : k} (h : W.toAffine.Nonsingular x y) : (y/x)^2=x+a := by
    have H := (equation_iff ..).mp h.1; simp [W] at H
    have hx := xv h; field_simp; linear_combination H
  have ratio {x y} (h : W.toAffine.Nonsingular x y) :
      χ (.some x y h)=(ι (y/x)-θ)/(ι (y/x)+θ) := by
    obtain ⟨H,eq⟩ := bp h
    rw [show χ (.some x y h)=_ from congrArg (NodalTorsion.tc V 0 0 θ) eq,NodalTorsion.tc_some]
    have nz := xv h; have ix : ι x≠0 := (_root_.map_ne_zero ι).mpr nz
    simp only [sub_zero,V,W,WeierstrassCurve.baseChange,WeierstrassCurve.map,_root_.map_zero,
      _root_.neg_zero,zero_sub,neg_mul,sub_neg_eq_add]
    have tr : ι (y/x)*ι x=ι y := by rw [←map_mul,div_mul_cancel₀ _ nz]
    rw [←tr,←sub_mul,←add_mul,mul_div_mul_right _ _ ix]
  have unit (P) : χ P ∈ unitary E := by
    rw [Unitary.mem_iff_self_mul_star]; cases P with
    | zero => exact (show χ 0 * star (χ 0)=1 by rw [atO,star_one,one_mul])
    | some x y h =>
      rw [ratio h,star_div₀,star_sub,star_add,θstar,
        show star (ι (y/x))=ι (y/x) by ext <;> dsimp [ι,E] <;> ring]
      simp only [sub_neg_eq_add,←sub_eq_add_neg]
      have d1 := sub_ne_zero.mpr (never (y/x)).1
      have d2 : ι (y/x)+θ≠0 := fun e ↦ (never _).2 (eq_neg_of_add_eq_zero_left e)
      field_simp [d1,d2]
  let φ : Multiplicative W.toAffine.Point →* unitary E :=
    { toFun := fun P ↦ ⟨χ P.toAdd,unit _⟩, map_one' := Subtype.ext atO,
      map_mul' := fun P Q ↦ Subtype.ext (mult P.toAdd Q.toAdd) }
  have ker (P : Multiplicative W.toAffine.Point) (e : φ P=1) : P=1 := by
    have H : χ P.toAdd=1 := congrArg Subtype.val e
    change P.toAdd=0; cases hp : P.toAdd with
    | zero => rfl
    | some x y h =>
      rw [hp,ratio h,div_eq_one_iff_eq (show ι (y/x)+θ≠0 from
        fun e ↦ (never _).2 (eq_neg_of_add_eq_zero_left e))] at H
      have x2 : (2:E)≠0 := by simpa only [map_ofNat] using ((_root_.map_ne_zero ι).mpr h2)
      exact False.elim ((mul_ne_zero x2 θnz) (by linear_combination -H))
  have sur : Function.Surjective φ := by
    rintro ⟨z,hz⟩; by_cases one : z=1
    · exact ⟨1,by rw [φ.map_one]; exact Subtype.ext one.symm⟩
    have zs := Unitary.mem_iff_self_mul_star.mp hz
    let T := θ*(1+z)/(1-z)
    have dn : 1-z≠0 := sub_ne_zero.mpr (Ne.symm one)
    have zn : z≠0 := by rintro rfl; simp at zs
    have sz : star z=z⁻¹ := by apply mul_left_cancel₀ zn; rw [zs,mul_inv_cancel₀ zn]
    have fixed : star T=T := by
      dsimp [T]; rw [star_div₀,star_mul,star_add,star_sub,star_one,sz,θstar];
      field_simp; ring
    have im0 : T.im=0 := by
      have H := congrArg QuadraticAlgebra.im fixed
      have I : -T.im=T.im := H
      exact (mul_eq_zero.mp (show 2*T.im=0 by linear_combination -I)).resolve_left h2
    let t := T.re
    have desc : ι t=T := by
      apply QuadraticAlgebra.ext
      · rfl
      · exact im0.symm
    let x := t^2-a; let y := t*x
    have xn : x≠0 := fun h ↦ hn ⟨t,by linear_combination -h⟩
    have h : W.toAffine.Nonsingular x y := by
      rw [nonsingular_iff',equation_iff]; simp only [W,zero_mul,add_zero]
      constructor
      · dsimp [x,y]; ring
      · by_cases tz : t=0
        · left; dsimp [x]; rw [tz]; ring_nf
          simpa using pow_ne_zero 2 (show a≠0 from fun h ↦ hn (h ▸ IsSquare.zero))
        · exact Or.inr (mul_ne_zero h2 (mul_ne_zero tz xn))
    refine ⟨Multiplicative.ofAdd (.some x y h),Subtype.ext ?_⟩
    change χ (.some x y h)=z; rw [ratio h,show y/x=t from mul_div_cancel_right₀ _ xn,div_eq_iff]
    · rw [desc]; dsimp [T]; field_simp; ring
    · exact fun h ↦ (never t).2 (eq_neg_of_add_eq_zero_left h)
  refine ⟨MulEquiv.ofBijective φ ⟨(injective_iff_map_eq_one φ).mpr ker,sur⟩,?_⟩
  intro x y h; change χ (.some x y h)*(ι y+θ*ι x)=ι y-θ*ι x
  have nz := xv h
  have tr : ι (y/x)*ι x=ι y := by rw [←map_mul,div_mul_cancel₀ _ nz]
  have dn : ι (y/x)+θ≠0 := fun e ↦ (never _).2 (eq_neg_of_add_eq_zero_left e)
  rw [ratio h,←tr,←add_mul,←sub_mul,←mul_assoc,div_mul_cancel₀ _ dn]

end
end MetaMathlibExt
