/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.Topology.Homotopy.Basic
import Mathlib.Analysis.Normed.Module.Normalize

/-!
# The complement of a coordinate sphere

In the unit sphere of the Euclidean sum of two real normed spaces, delete the points with
second coordinate zero. The remaining points are parametrized by the direction of their
second coordinate and the first coordinate in an open ball.

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), §2.B,
  p. 176. The Euclidean complement and retraction are posed as an exercise in Exercise 4(a).
  Page numbers here are those of that edition.
-/

public noncomputable section

open Metric WithLp NormedSpace

namespace CoordinateSphere

variable (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Complement of the first coordinate sphere.** In the unit sphere of the $\ell^2$ sum
of real normed spaces $E$ and $F$, the complement of the sphere in $E\times\{0\}$ consists
of the points whose second coordinate is nonzero.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.B, p. 176, for the coordinate subspheres in the question posed as an
exercise in Exercise 4. The normed-space formulation is derived here. -/
abbrev Complement := {x : sphere (0 : WithLp 2 (E × F)) 1 // x.val.snd ≠ 0}

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem mem_firstAxis_iff (z : sphere (0 : WithLp 2 (E × F)) 1) :
    z.val ∈ Set.range (fun v : sphere (0 : E) 1 => toLp 2 (v.val, (0 : F))) ↔ z.val.snd = 0 := by
  constructor
  · rintro ⟨v, hv⟩
    exact (congrArg WithLp.snd hv).symm
  · intro h
    have q := prod_norm_sq_eq_of_L2 z.val
    rw [h, norm_zero, zero_pow (by decide : 2 ≠ 0), add_zero, norm_eq_of_mem_sphere, one_pow] at q
    refine ⟨⟨z.val.fst, mem_sphere_zero_iff_norm.mpr (by nlinarith [norm_nonneg z.val.fst])⟩,
      ofLp_injective 2 (Prod.ext rfl h.symm)⟩

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
private lemma squares (x : Complement E F) : ‖x.val.val.fst‖ ^ 2 + ‖x.val.val.snd‖ ^ 2 = 1 := by
  rw [← prod_norm_sq_eq_of_L2, norm_eq_of_mem_sphere, one_pow]

private def coords (x : Complement E F) : sphere (0 : F) 1 × ball (0 : E) 1 :=
  (⟨normalize x.val.val.snd, mem_sphere_zero_iff_norm.mpr (norm_normalize x.property)⟩,
    ⟨x.val.val.fst, mem_ball_zero_iff.mpr (by
      have h := squares E F x
      nlinarith [sq_pos_of_pos (norm_pos_iff.mpr x.property), norm_nonneg x.val.val.fst])⟩)

private def height (x : ball (0 : E) 1) := Real.sqrt (1 - ‖x.val‖ ^ 2)

omit [NormedSpace ℝ E] in
private lemma height_pos (x : ball (0 : E) 1) : 0 < height E x := by
  apply Real.sqrt_pos.mpr
  have h := mem_ball_zero_iff.mp x.property
  nlinarith [sq_nonneg (1 - ‖x.val‖), norm_nonneg x.val, mul_self_lt_mul_self (norm_nonneg x.val) h]

private def assemble (p : sphere (0 : F) 1 × ball (0 : E) 1) : Complement E F := by
  let a := height E p.2
  let z := toLp 2 (p.2.val, a • p.1.val)
  have ha : 0 < a := height_pos E _
  have ha2 : a ^ 2 = 1 - ‖p.2.val‖ ^ 2 := Real.sq_sqrt (Real.sqrt_pos.mp ha).le
  have hz : ‖z‖ ^ 2 = 1 := by
    rw [prod_norm_sq_eq_of_L2]; change ‖p.2.val‖ ^ 2 + ‖a • p.1.val‖ ^ 2 = 1
    rw [norm_smul_of_nonneg ha.le, norm_eq_of_mem_sphere, mul_one, ha2]; ring
  exact ⟨⟨z, mem_sphere_zero_iff_norm.mpr (by nlinarith [norm_nonneg z])⟩,
    smul_ne_zero ha.ne' (ne_of_mem_sphere p.1.property one_ne_zero)⟩

private def ballCoords : Complement E F ≃ₜ sphere (0 : F) 1 × ball (0 : E) 1 where
  toFun := coords E F
  invFun := assemble E F
  left_inv x := by
    apply Subtype.ext; apply Subtype.ext; apply ofLp_injective 2; apply Prod.ext
    · rfl
    · change height E (coords E F x).2 • normalize x.val.val.snd = x.val.val.snd
      have h : height E (coords E F x).2 = ‖x.val.val.snd‖ := by
        change Real.sqrt (1 - ‖x.val.val.fst‖ ^ 2) = _
        rw [show 1 - ‖x.val.val.fst‖ ^ 2 = ‖x.val.val.snd‖ ^ 2 by linarith [squares E F x],
          Real.sqrt_sq (norm_nonneg _)]
      rw [h, norm_smul_normalize]
  right_inv p := by
    apply Prod.ext
    · apply Subtype.ext
      exact (normalize_smul_of_pos (height_pos E p.2) p.1.val).trans
        (normalize_eq_self_of_norm_eq_one (norm_eq_of_mem_sphere _))
    · rfl
  continuous_toFun := by
    apply Continuous.prodMk <;> apply Continuous.subtype_mk
    · change Continuous (fun x : Complement E F => ‖x.val.val.snd‖⁻¹ • x.val.val.snd)
      fun_prop (disch := exact fun x => norm_ne_zero_iff.mpr x.property)
    · exact (WithLp.continuous_fst 2 E F).comp (continuous_subtype_val.comp continuous_subtype_val)
  continuous_invFun := by
    apply Continuous.subtype_mk; apply Continuous.subtype_mk
    change Continuous (fun p : sphere (0 : F) 1 × ball (0 : E) 1 =>
      toLp 2 (p.2.val, Real.sqrt (1 - ‖p.2.val‖ ^ 2) • p.1.val))
    fun_prop

/-- **The complement of a coordinate sphere is a product.** For real normed spaces $E,F$,
the unit sphere of $E\oplus_2 F$ minus the first coordinate sphere is homeomorphic to
$S(F)\times E$, where $S(F)$ is the unit sphere in $F$. The sphere coordinate of $(x,y)$
is $y/\|y\|$.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.B, p. 176. The Euclidean product description is posed as an exercise in
Exercise 4(a); the formula and the formulation for real normed spaces are derived here. -/
def complementHomeomorph : Complement E F ≃ₜ sphere (0 : F) 1 × E :=
  (ballCoords E F).trans ((Homeomorph.refl _).prodCongr Homeomorph.unitBall.symm)

theorem complementHomeomorph_direction (x : Complement E F) :
    ((complementHomeomorph E F x).1 : F) = ‖x.val.val.snd‖⁻¹ • x.val.val.snd := by
  unfold complementHomeomorph; rfl

/-- **The second coordinate sphere inside the complement of the first.** For real normed
spaces $E,F$, this inclusion sends a unit vector $v\in F$ to $(0,v)$ in the unit sphere of
$E\oplus_2 F$, outside the first coordinate sphere.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.B, p. 176, for the Euclidean coordinate inclusions in the question posed
as an exercise in Exercise 4(a). The normed-space formulation is derived here. -/
@[expose] def axis (v : sphere (0 : F) 1) : Complement E F :=
  ⟨⟨toLp 2 (0, v.val), mem_sphere_zero_iff_norm.mpr (by
      have h := prod_norm_sq_eq_of_L2 (toLp 2 ((0 : E), v.val))
      simp only [toLp_fst, toLp_snd, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_add,
        norm_eq_of_mem_sphere, one_pow] at h
      nlinarith [norm_nonneg (toLp 2 ((0 : E), v.val))])⟩, ne_of_mem_sphere v.property one_ne_zero⟩

theorem complementHomeomorph_axis (v : sphere (0 : F) 1) :
    complementHomeomorph E F (axis E F v) = (v, 0) := by
  apply Prod.ext
  · exact Subtype.ext (normalize_eq_self_of_norm_eq_one (norm_eq_of_mem_sphere v))
  · apply Homeomorph.unitBall.injective
    change Homeomorph.unitBall (Homeomorph.unitBall.symm ((coords E F (axis E F v)).2)) = _
    rw [Homeomorph.apply_symm_apply]
    exact Subtype.ext (Homeomorph.coe_unitBall_apply_zero).symm

/-- **The complement strongly deformation retracts onto the second coordinate sphere.**
In the unit sphere of the $\ell^2$ sum of real normed spaces $E,F$, remove the first
coordinate sphere. The identity on the complement is homotopic to projection onto the
second coordinate sphere followed by inclusion. Every point of that sphere is fixed
throughout the homotopy.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.B, p. 176. The Euclidean deformation retraction is posed as an exercise in
Exercise 4(a); the relative homotopy for normed spaces is derived here. -/
def complementHomotopy :
    let e := complementHomeomorph E F
    let r : C(Complement E F, Complement E F) :=
      ⟨fun x => e.symm ((e x).1, 0), by fun_prop⟩
    (ContinuousMap.id _).HomotopyRel r (Set.range (axis E F)) := by
  intro e r
  refine { toFun := fun (t,x) => e.symm ((e x).1, (1 - t.val) • (e x).2),
           continuous_toFun := by fun_prop, map_zero_left := ?_, map_one_left := ?_, prop' := ?_ }
  · intro x; simp
  · intro x; simp [r]
  · rintro t _ ⟨v,rfl⟩
    change e.symm ((e (axis E F v)).1, (1 - t.val) • (e (axis E F v)).2) = axis E F v
    rw [show e (axis E F v) = (v, 0) from complementHomeomorph_axis E F v, smul_zero,
      ← complementHomeomorph_axis E F v, e.symm_apply_apply]

theorem complementHomeomorph_symm_zero (v : sphere (0 : F) 1) :
    (complementHomeomorph E F).symm (v, 0) = axis E F v :=
  (complementHomeomorph E F).symm_apply_eq.mpr (complementHomeomorph_axis E F v).symm

theorem complementHomotopy_coords (t : unitInterval) (x : Complement E F) :
    let e := complementHomeomorph E F
    e (complementHomotopy E F (t, x)) = ((e x).1, (1 - t.val) • (e x).2) := by
  intro e
  exact e.apply_symm_apply _

end CoordinateSphere
