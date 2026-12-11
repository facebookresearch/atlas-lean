/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Numerical.CiarletFiniteElement
import Mathlib.Tactic.NormNum

/-! # Tests for Ciarlet finite elements and local interpolation -/

namespace MathlibExtTest.Analysis.Numerical.CiarletFiniteElement

open Set MathlibExt.Analysis.Numerical
open MathlibExt.Analysis.Domain.BoundedLipschitzDomain
open scoped RealInnerProductSpace

private def constantMap {K : Type*} : ℝ →ₗ[ℝ] (K → ℝ) :=
  LinearMap.pi fun _ : K => LinearMap.id

private def pointDof {K : Type*} (x : K) : LinearMap.range (constantMap (K := K)) →ₗ[ℝ] ℝ :=
  (LinearMap.proj x).comp (LinearMap.range (constantMap (K := K))).subtype

private theorem constant_eq_at {K : Type*} (v : LinearMap.range (constantMap (K := K)))
    (x y : K) : v.val x = v.val y := by
  obtain ⟨c, hc⟩ := v.property
  exact (congrFun hc x).symm.trans (congrFun hc y)

private noncomputable def constantElement {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (x : K) (hd : 1 ≤ d) (hn : (interior K).Nonempty)
    (hl : IsBoundedLipschitzDomain (interior K)) (hc : closure (interior K) = K) :
    CiarletFiniteElement d ℝ := by
  classical
  exact {
    dimension_pos := hd
    cell := K
    interior_nonempty := hn
    interior_lipschitz := hl
    closure_interior := hc
    localSpace := LinearMap.range constantMap
    dofs := {pointDof x}
    unisolvent := by
      let i : ({pointDof x} : Finset _) := ⟨pointDof x, Finset.mem_singleton_self _⟩
      constructor
      · intro v w h
        have he : v.val x = w.val x := congrFun h i
        apply Subtype.ext
        funext y
        exact (constant_eq_at v y x).trans (he.trans (constant_eq_at w x y))
      · intro a
        refine ⟨⟨constantMap (a i), ⟨a i, rfl⟩⟩, ?_⟩
        funext j
        have hj : j = i := Subtype.ext (Finset.mem_singleton.mp j.property)
        subst j
        rfl }

/-- Point evaluation at `x`, on all functions on the cell. -/
private def pointEval {K : Type*} (x : K) : (⊤ : Submodule ℝ (K → ℝ)) →ₗ[ℝ] ℝ :=
  (LinearMap.proj x).comp (⊤ : Submodule ℝ (K → ℝ)).subtype

/-- Point evaluation on all functions extends the constant element's degree of freedom. -/
private theorem pointEval_extends {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))} (x : K)
    (hd : 1 ≤ d) (hn : (interior K).Nonempty) (hl : IsBoundedLipschitzDomain (interior K))
    (hc : closure (interior K) = K) (i : (constantElement x hd hn hl hc).dofs) :
    (pointEval x).comp (Submodule.inclusion le_top) = i.val := by
  rw [Finset.mem_singleton.mp i.property]
  rfl

/-- Interpolation from the extended point evaluation sends every function to a constant. -/
private theorem interpolant_constantElement {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (x y : K) (hd : 1 ≤ d) (hn : (interior K).Nonempty)
    (hl : IsBoundedLipschitzDomain (interior K)) (hc : closure (interior K) = K) (f : K → ℝ) :
    ((constantElement x hd hn hl hc).interpolant le_top (fun _ => pointEval x)
      (pointEval_extends x hd hn hl hc) ⟨f, Submodule.mem_top⟩).val y = f x := by
  classical
  set F := constantElement x hd hn hl hc
  let i : F.dofs := ⟨pointDof x, Finset.mem_singleton_self _⟩
  let v := F.interpolant le_top (fun _ => pointEval x) (pointEval_extends x hd hn hl hc)
    ⟨f, Submodule.mem_top⟩
  have he : v.val x = f x := by
    change F.evaluationEquiv (F.evaluationEquiv.symm (fun _ => f x)) i = f x
    rw [LinearEquiv.apply_symm_apply]
  exact (constant_eq_at v y x).trans he

/-! ### A concrete cell: the closed unit ball of the line -/

private theorem norm_fin_one (y : EuclideanSpace ℝ (Fin 1)) : ‖y‖ = |y 0| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]

private theorem dist_fin_one (y x : EuclideanSpace ℝ (Fin 1)) : dist y x = |y 0 - x 0| := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_one, Real.dist_eq, sq_abs, Real.sqrt_sq_eq_abs]

private theorem inner_fin_one (y x : EuclideanSpace ℝ (Fin 1)) : ⟪y, x⟫ = y 0 * x 0 := by
  simp [PiLp.inner_apply, mul_comm]

private theorem half_line_key (a x : ℝ) (hx : x = 1 ∨ x = -1) :
    (|a| < 1 ∧ |a - x| < 1) ↔ (|a - x| < 1 ∧ -1 < -(a * x)) := by
  rcases hx with rfl | rfl
  · constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h2, ?_⟩
      have := (abs_lt.mp h1).2
      linarith
    · rintro ⟨h2, h3⟩
      refine ⟨abs_lt.mpr ⟨?_, ?_⟩, h2⟩
      · have := (abs_lt.mp h2).1
        linarith
      · linarith
  · constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h2, ?_⟩
      have := (abs_lt.mp h1).1
      linarith
    · rintro ⟨h2, h3⟩
      refine ⟨abs_lt.mpr ⟨?_, ?_⟩, h2⟩
      · linarith
      · have := (abs_lt.mp h2).2
        linarith

/-- The open unit ball of the line is a bounded Lipschitz domain: at each of its two boundary
points the chart has radius one, the inward unit normal and a constant function. -/
private theorem ball_isBoundedLipschitzDomain :
    IsBoundedLipschitzDomain (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1) := by
  refine ⟨Metric.isOpen_ball, Metric.isBounded_ball, ?_⟩
  intro x₀ hx₀
  rw [frontier_ball (0 : EuclideanSpace ℝ (Fin 1)) one_ne_zero, mem_sphere_zero_iff_norm] at hx₀
  have h0 : |x₀ 0| = 1 := by
    rw [← norm_fin_one]
    exact hx₀
  refine ⟨1, one_pos, -x₀, by rw [norm_neg]; exact hx₀, 0, fun _ => -1,
    LipschitzWith.const (-1), fun _ _ => rfl, ?_⟩
  ext y
  simp only [Set.mem_inter_iff, Metric.mem_ball, dist_zero_right, Set.mem_ofPred_eq,
    inner_neg_right]
  rw [norm_fin_one, dist_fin_one, inner_fin_one]
  exact half_line_key _ _ ((abs_eq zero_le_one).mp h0)

private theorem interior_unitBall :
    interior (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) = Metric.ball 0 1 :=
  interior_closedBall 0 one_ne_zero

private theorem unitBall_interior_nonempty :
    (interior (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1)).Nonempty := by
  rw [interior_unitBall]
  exact ⟨0, Metric.mem_ball_self one_pos⟩

private theorem unitBall_interior_lipschitz :
    IsBoundedLipschitzDomain (interior (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1)) := by
  rw [interior_unitBall]
  exact ball_isBoundedLipschitzDomain

private theorem unitBall_closure_interior :
    closure (interior (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1)) =
      Metric.closedBall 0 1 := by
  rw [interior_unitBall, closure_ball 0 one_ne_zero]

/-- The centre of the closed unit ball. -/
private def origin : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 :=
  ⟨0, Metric.mem_closedBall_self zero_le_one⟩

/-- The cell conditions can be met: the constant element on the closed unit ball of the line. -/
private noncomputable def unitBallElement : CiarletFiniteElement 1 ℝ :=
  constantElement origin le_rfl unitBall_interior_nonempty unitBall_interior_lipschitz
    unitBall_closure_interior

-- On the closed unit ball, interpolation by point evaluation at the centre gives the constant
-- function with value `f 0`.
example (f : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 → ℝ)
    (y : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) :
    (unitBallElement.interpolant le_top (fun _ => pointEval origin)
      (pointEval_extends origin le_rfl unitBall_interior_nonempty unitBall_interior_lipschitz
        unitBall_closure_interior) ⟨f, Submodule.mem_top⟩).val y = f origin :=
  interpolant_constantElement origin y le_rfl unitBall_interior_nonempty
    unitBall_interior_lipschitz unitBall_closure_interior f

-- One nonzero coordinate functional cannot identify a two-dimensional local space.
example : ¬ Function.Bijective (evaluateDofs ({LinearMap.fst ℝ ℝ ℝ} : Finset ((ℝ × ℝ) →ₗ[ℝ] ℝ))) := by
  classical
  intro h
  have he : (0, 1) = ((0, 0) : ℝ × ℝ) := h.injective (by
    funext i
    have hi := Finset.mem_singleton.mp i.property
    change i.val (0, 1) = i.val (0, 0)
    rw [hi]
    rfl)
  have hbad := congrArg Prod.snd he
  norm_num at hbad

end MathlibExtTest.Analysis.Numerical.CiarletFiniteElement
