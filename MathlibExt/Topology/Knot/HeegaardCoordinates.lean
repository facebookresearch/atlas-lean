/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.UnitInterval
import Mathlib.Data.Fin.VecNotation
public import Mathlib.Topology.Compactification.OnePoint.Sphere
import Mathlib.Tactic

noncomputable section
open Set Function Metric Topology Module
open scoped OnePoint unitInterval RealInnerProductSpace
namespace TorusKnot

private lemma unit_eq (u : Circle) : (u : ℂ).re ^ 2 + (u : ℂ).im ^ 2 = 1 := by
  simpa only [sq, ← Complex.normSq_apply] using (Circle.normSq_coe u)
private lemma abs_re (u : Circle) : |(u : ℂ).re| ≤ 1 := by
  simpa using (Complex.abs_re_le_norm (u : ℂ))
private lemma root3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
private lemma den (u : Circle) : 0 < 2 + (u : ℂ).re := by linarith [(abs_le.mp (abs_re u)).1]
private lemma den' (u : Circle) : 0 < 2 - (u : ℂ).re := by linarith [(abs_le.mp (abs_re u)).2]
-- Stereography changes the meridional angle on the radius-two torus. This circle
-- homeomorphism adjusts that angle, not merely its homotopy class.
private def spin (u : Circle) : Circle :=
  ⟨⟨(1+2*(u : ℂ).re)/(2+(u : ℂ).re), Real.sqrt 3*(u : ℂ).im/(2+(u : ℂ).re)⟩, by
    change _ ∈ sphere (0 : ℂ) 1
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm]
    simp only [Complex.normSq_apply, one_pow]; field_simp [(den u).ne']
    nlinarith [unit_eq u, root3,
      congrArg (· * (u : ℂ).im^2) root3]⟩
private def unspin (u : Circle) : Circle :=
  ⟨⟨(2*(u : ℂ).re-1)/(2-(u : ℂ).re), Real.sqrt 3*(u : ℂ).im/(2-(u : ℂ).re)⟩, by
    change _ ∈ sphere (0 : ℂ) 1
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm]
    simp only [Complex.normSq_apply, one_pow]; field_simp [(den' u).ne']; nlinarith [unit_eq u,
      congrArg (· * (u : ℂ).im^2) root3]⟩
private lemma complex_cont {S : Type*} [TopologicalSpace S] {a b : S → ℝ} (ha : Continuous a)
    (hb : Continuous b) : Continuous (fun x ↦ Complex.mk (a x) (b x)) :=
  Complex.equivRealProdCLM.symm.continuous.comp (ha.prodMk hb)
private def meridianAngle : Circle ≃ₜ Circle where
  toFun := spin
  invFun := unspin
  left_inv u := by
    have hd := (den u).ne'; have he := (den' (spin u)).ne'
    apply Subtype.ext
    apply Complex.ext <;> dsimp [unspin, spin] at * <;> field_simp <;> ring_nf; norm_num; ring
  right_inv u := by
    have hd := (den' u).ne'; have he := (den (unspin u)).ne'
    apply Subtype.ext
    apply Complex.ext <;> dsimp [unspin, spin] at * <;> field_simp <;> ring_nf; norm_num; ring
  continuous_toFun := by
    apply Continuous.subtype_mk; apply complex_cont <;>
      fun_prop (disch := exact fun u ↦ (den u).ne')
  continuous_invFun := by
    apply Continuous.subtype_mk; apply complex_cont <;>
      fun_prop (disch := exact fun u ↦ (den' u).ne')

private def phase := AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero
private def phase₂ := phase.trans meridianAngle
private def rePart (v : Fin 4 → ℝ) : ℂ := ⟨v 0, v 1⟩
private def imPart (v : Fin 4 → ℝ) : ℂ := ⟨v 3, v 2⟩
private lemma part_sq (z : EuclideanSpace ℝ (Fin 4)) :
    ‖rePart z‖^2 + ‖imPart z‖^2 = ‖z‖^2 := by
  simp [rePart, imPart, Complex.sq_norm, Complex.normSq_apply, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_succ]; ring
private def radius (t : I) := Real.sqrt (1-t.val^2)
private lemma radius_sq (t : I) : radius t ^ 2 = 1-t.val^2 :=
  Real.sq_sqrt (by nlinarith [sq_nonneg (1-t.val), mul_nonneg (sub_nonneg.mpr t.2.2) t.2.1])
private lemma radius_pos (t : I) (h : t ≠ 1) : 0 < radius t := by
  apply Real.sqrt_pos.mpr
  have ht : t.val < 1 := lt_of_le_of_ne t.2.2 (fun e ↦ h (Subtype.ext e))
  nlinarith [mul_pos (sub_pos.mpr ht) (show 0 < 1+t.val by linarith [t.2.1])]

/-- **Heegaard torus coordinates for the round three-sphere.** Two circular angles and
one height parametrize the sphere. The first angle alone survives at height zero, the
second alone at height one; at all intermediate heights both angles are retained.

Source: Follows the standard two-solid-torus decomposition used by A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.2, Example 1.24, pp. 47–49. The height and phase coordinates are derived here. -/
public def heegaard : C(I × UnitAddCircle × UnitAddCircle, sphere (0 : EuclideanSpace ℝ
    (Fin 4)) 1) where
  toFun p := ⟨WithLp.toLp 2 ![radius p.1 * (phase p.2.1 : ℂ).re, radius p.1 * (phase p.2.1 : ℂ).im,
        p.1.val * (phase₂ p.2.2 : ℂ).im, p.1.val * (phase₂ p.2.2 : ℂ).re], by
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀
      (norm_nonneg _) zero_le_one, EuclideanSpace.real_norm_sq_eq]
    simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]; dsimp
    nlinarith [congrArg (radius p.1 ^2 * ·) (unit_eq (phase p.2.1)),
      congrArg (p.1.val^2 * ·) (unit_eq (phase₂ p.2.2)), radius_sq p.1]⟩
  continuous_toFun := by
    apply Continuous.subtype_mk; apply (PiLp.continuous_toLp 2 _).comp
    apply continuous_pi; intro i; fin_cases i <;> dsimp [radius] <;> fun_prop
private lemma re_heeg (t : I) (x y : UnitAddCircle) : rePart (heegaard (t, x, y)).val =
    (radius t : ℂ) * (phase x : ℂ) := by apply Complex.ext <;> simp [rePart, heegaard]
private lemma im_heeg (t : I) (x y : UnitAddCircle) : imPart (heegaard (t, x, y)).val =
    (t.val : ℂ) * (phase₂ y : ℂ) := by apply Complex.ext <;> simp [imPart, heegaard]
private lemma parts_ext {z w : EuclideanSpace ℝ (Fin 4)} (h : rePart z = rePart w)
    (k : imPart z = imPart w) : z = w := by
  ext i; fin_cases i; exacts [congrArg Complex.re h, congrArg Complex.im h,
    congrArg Complex.im k, congrArg Complex.re k]
private lemma recover (e : UnitAddCircle ≃ₜ Circle) (z : ℂ) :
    ∃ a : UnitAddCircle, (‖z‖ : ℂ) * (e a : ℂ) = z := by
  by_cases h : z = 0
  · exact ⟨0, by simp [h]⟩
  · let u : Circle := ⟨(‖z‖ : ℂ)⁻¹*z, by
      change _ ∈ sphere (0 : ℂ) 1; rw [mem_sphere_zero_iff_norm]
      simp [inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]⟩
    refine ⟨e.symm u, ?_⟩; rw [e.apply_symm_apply]; change _ * (_⁻¹ * z) = z
    rw [← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast (norm_ne_zero_iff.mpr h)), one_mul]
public theorem heegaard_quotient : IsQuotientMap heegaard := by
  apply IsQuotientMap.of_surjective_continuous _ heegaard.continuous
  intro z; let a := rePart z.val; let b := imPart z.val
  have h : ‖a‖^2 + ‖b‖^2 = 1 :=
    (part_sq z.val).trans (by rw [mem_sphere_zero_iff_norm.mp z.2]; norm_num)
  let t : I := ⟨‖b‖, norm_nonneg _, by nlinarith [sq_nonneg ‖a‖, norm_nonneg b]⟩
  have ht : radius t = ‖a‖ := by
    apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (norm_nonneg a)).mp
    change radius t ^2 = ‖a‖^2; rw [radius_sq]; change 1-‖b‖^2 = _; linarith
  obtain ⟨x, hx⟩ := recover phase a; obtain ⟨y, hy⟩ := recover phase₂ b
  refine ⟨(t, x, y), Subtype.ext (parts_ext ?_ ?_)⟩
  · rw [re_heeg, ht]; exact hx
  · rw [im_heeg]; exact hy
public theorem heegaard_eq (p q : I × UnitAddCircle × UnitAddCircle) :
    heegaard p = heegaard q ↔ p.1 = q.1 ∧ (p.1 = 1 ∨ p.2.1 = q.2.1) ∧
      (p.1 = 0 ∨ p.2.2 = q.2.2) := by
  rcases p with ⟨t, x, y⟩;rcases q with ⟨s, u, v⟩;constructor
  · intro eq; have a := congrArg (fun z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ↦ rePart z.val) eq
    have b := congrArg (fun z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ↦ imPart z.val) eq
    change rePart _ = rePart _ at a; change imPart _ = imPart _ at b
    rw [re_heeg, re_heeg] at a; rw [im_heeg, im_heeg] at b
    have h := congrArg norm b
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Circle.norm_coe,
      mul_one, abs_of_nonneg t.2.1, abs_of_nonneg s.2.1] at h
    obtain rfl : t = s := Subtype.ext h; refine ⟨rfl, ?_, ?_⟩
    · by_cases he : t = 1; · exact Or.inl he
      exact Or.inr (phase.injective (Subtype.ext (mul_left_cancel₀ (by exact_mod_cast
        (radius_pos t he).ne') a)))
    · by_cases he : t = 0; · exact Or.inl he
      have hne : t.val ≠ 0 := fun e ↦ he (Subtype.ext e)
      exact Or.inr (phase₂.injective (Subtype.ext (mul_left_cancel₀ (by exact_mod_cast hne) b)))
  · rintro ⟨rfl, hx, hy⟩; apply Subtype.ext; apply parts_ext
    · rw [re_heeg, re_heeg]; rcases hx with h | rfl
      · change t = 1 at h; subst t; simp [radius]
      · rfl
    · rw [im_heeg, im_heeg]; rcases hy with h | rfl
      · change t = 0 at h; subst t; simp
      · rfl

private def poleVec : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 3 1
private lemma pole_unit : ‖poleVec‖ = 1 := by simp [poleVec]
private lemma perpendicular (v : EuclideanSpace ℝ (Fin 4)) : v ∈ (ℝ ∙ poleVec)ᗮ ↔ v 3 = 0 := by
  rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
  simp [poleVec, EuclideanSpace.inner_single_right]
private def kappa : ℝ := 2 / Real.sqrt 3
private lemma kpos : 0 < kappa := by unfold kappa; positivity
private lemma ksq : kappa^2 = 4/3 := by unfold kappa; rw [div_pow, root3]; norm_num
private def flat : EuclideanSpace ℝ (Fin 3) ≃ₜ (ℝ ∙ poleVec)ᗮ where
  toFun p := ⟨WithLp.toLp 2 ![kappa*p 0, kappa*p 1, kappa*p 2, 0], (perpendicular _).mpr rfl⟩
  invFun w := WithLp.toLp 2 ![w.val 0 / kappa, w.val 1 / kappa, w.val 2 / kappa]
  left_inv p := by ext i; fin_cases i <;> dsimp <;> field_simp [kpos.ne']
  right_inv w := by
    apply Subtype.ext; ext i; fin_cases i <;> dsimp
    all_goals first | exact ((perpendicular _).mp w.2).symm | field_simp [kpos.ne']
  continuous_toFun := by apply Continuous.subtype_mk; apply (PiLp.continuous_toLp 2 _).comp
                         apply continuous_pi; intro i; fin_cases i <;> dsimp <;> fun_prop
  continuous_invFun := by apply (PiLp.continuous_toLp 2 _).comp; apply continuous_pi
                          intro i; fin_cases i <;> dsimp <;> fun_prop

/-- **Three-space and its point at infinity in Heegaard coordinates.**
The one-point compactification of Euclidean three-space is identified with the round
three-sphere by scaled inverse stereographic projection from the last coordinate pole.

Source: The compactification in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.2, Example 1.24, p. 47; the coordinate normalization is derived here. -/
public def compactify : OnePoint (EuclideanSpace ℝ (Fin 3)) ≃ₜ sphere (0 : EuclideanSpace ℝ
    (Fin 4)) 1 :=
  flat.onePointCongr.trans (onePointHyperplaneHomeoUnitSphere pole_unit)
public theorem infinity : (compactify ∞).val = EuclideanSpace.single (3 : Fin 4) (1 : ℝ) := by
  unfold compactify; rfl

/-- **The standard torus of revolution.** The two angular coordinates give the usual
torus with major radius two and tube radius one, centred on the vertical axis.

Source: Standard torus used in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.2, Example 1.24, p. 47; the radii are a choice of coordinates. -/
public def revolution : C(UnitAddCircle × UnitAddCircle, EuclideanSpace ℝ (Fin 3)) where
  toFun p := WithLp.toLp 2 ![(2+(phase p.2 : ℂ).re)*(phase p.1 : ℂ).re,
    (2+(phase p.2 : ℂ).re)*(phase p.1 : ℂ).im, (phase p.2 : ℂ).im]
  continuous_toFun := by apply (PiLp.continuous_toLp 2 _).comp; apply continuous_pi
                         intro i; fin_cases i <;> dsimp <;> fun_prop
private lemma seam_norm (x y : UnitAddCircle) : ‖(flat (revolution (x, y))).val‖^2 =
    (4/3)*(5+4*(phase y : ℂ).re) := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  change (kappa * ((2+_)*_))^2 + ((kappa*((2+_)*_))^2 + ((kappa*(phase y : ℂ).im)^2 + (0:ℝ)^2)) = _
  simp only [mul_pow, ksq]
  have h := congrArg ((2+(phase y : ℂ).re)^2 * ·) (unit_eq (phase x))
  nlinarith [unit_eq (phase y)]

public theorem seam_coordinates (x y : UnitAddCircle) :
    compactify (revolution (x, y)) = heegaard (⟨1/2, by norm_num⟩, x, y) := by
  apply Subtype.ext
  change stereoInvFunAux poleVec ((flat (revolution (x, y))).val) = _
  rw [stereoInvFunAux_apply, seam_norm]
  have hr : radius (⟨1/2, by norm_num⟩ : I) = Real.sqrt 3/2 := by
    apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    change radius _ ^ 2 = _; rw [radius_sq]; norm_num [div_pow, root3]
  let c := (phase y : ℂ).re; let d := (phase y : ℂ).im
  let v : ℝ := (4/3)*(5+4*c)
  have kv : kappa = 2*Real.sqrt 3/3 := by unfold kappa; field_simp; nlinarith [root3]
  have dc : 2+c ≠ 0 := (den _).ne'
  have dv : v+4 = (16/3)*(2+c) := by dsimp [v]; ring
  have dv' : v-4 = (8/3)*(1+2*c) := by dsimp [v]; ring
  have first (w : ℝ) : (v+4)⁻¹ * (4*(kappa*((2+c)*w)) + (v-4)*0) =
      radius ⟨1/2, by norm_num⟩ * w := by
    rw [hr, dv, kv]; field_simp [dc]; ring
  ext i; fin_cases i
  · exact first (phase x : ℂ).re
  · exact first (phase x : ℂ).im
  · change (v+4)⁻¹ * (4*(kappa*d)+(v-4)*0) = (1/2)*(Real.sqrt 3*d/(2+c))
    rw [dv, kv]; field_simp [dc]; ring
  · change (v+4)⁻¹ * (4*0+(v-4)*1) = (1/2)*((1+2*c)/(2+c))
    rw [dv, dv']; field_simp [dc]; ring

@[simp] public theorem revolution_coordinates (x y : ℝ) :
    revolution ((x / (2 * Real.pi) : ℝ), (y / (2 * Real.pi) : ℝ)) =
      WithLp.toLp 2 ![(2 + Real.cos y) * Real.cos x,
        (2 + Real.cos y) * Real.sin x, Real.sin y] := by
  have E (r : ℝ) : phase ((r/(2*Real.pi):ℝ) : UnitAddCircle) = Circle.exp r := by
    rw [phase, AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk]
    congr 1; field_simp
  ext i; fin_cases i <;> change (WithLp.toLp 2 ![_, _, _] : EuclideanSpace ℝ (Fin 3)) _ = _
  all_goals dsimp only [revolution, ContinuousMap.coe_mk, PiLp.toLp_apply]
  all_goals simp [E, Circle.coe_exp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

public theorem compactify_zero : compactify ((0 : EuclideanSpace ℝ
    (Fin 3)) : OnePoint _) = -compactify ∞ := by
  apply Subtype.ext
  change stereoInvFunAux poleVec ((flat 0).val) = -poleVec
  have eq : (flat 0).val = 0 := by ext i; fin_cases i <;> simp [flat]
  rw [eq, stereoInvFunAux_apply]; norm_num
  module

end TorusKnot
end
