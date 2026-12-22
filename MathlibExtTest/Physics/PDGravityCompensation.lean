/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Physics.PDGravityCompensation
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Tactic.NormNum

/-!
# Tests for PD setpoint control with gravity compensation

`MathlibExtTest.Physics.PDGravityCompensation` tests the energy identity with nonzero velocity
and all continuation and convergence conclusions for a one-dimensional robot with unit inertia
and positive-definite unit gains, starting away from the setpoint.
-/

namespace MathlibExtTest.Physics.PDGravityCompensation

open Filter Matrix Set
open scoped Topology Matrix.Norms.Elementwise

local notation "E" => EuclideanSpace ℝ (Fin 1)

private noncomputable def field (p : E) : E × E → E × E :=
  fun z => (z.2, p - z.1 - z.2)

private noncomputable def energy (p : E) : E × E → ℝ := fun z =>
  1 / 2 * ‖p - z.1‖ ^ 2 + 1 / 2 * ‖z.2‖ ^ 2

private theorem robot_result (p γ : E) :
    (∀ (I : Set ℝ) (x : ℝ → E × E),
      (∀ t ∈ I, HasDerivWithinAt x (field p (x t)) I t) → ∀ t ∈ I,
      HasDerivWithinAt (fun s => energy p (x s)) (-‖(x t).2‖ ^ 2) I t ∧
        -‖(x t).2‖ ^ 2 ≤ 0) ∧
    ∀ x₀ : E × E, IsCompact {z | energy p z ≤ energy p x₀} ∧
      ∃ x : ℝ → E × E, x 0 = x₀ ∧
        (∀ t ∈ Ici 0, HasDerivWithinAt x (field p (x t)) (Ici 0) t) ∧
        (∀ t : ℝ, 0 ≤ t → energy p (x t) ≤ energy p x₀) ∧
        Tendsto (fun t => (x t).1) atTop (𝓝 p) ∧
        Tendsto (fun t => (x t).2) atTop (𝓝 (0 : E)) ∧
        ∀ (I : Set ℝ) (y : ℝ → E × E), I.OrdConnected → 0 ∈ I → y 0 = x₀ →
          (∀ t ∈ I, HasDerivWithinAt y (field p (y t)) I t) → EqOn x y (I ∩ Ici 0) := by
  have h := WantedExt.Physics.pd_gravityCompensation_setpoint
    (n := 1) (fun _ => (1 : Matrix (Fin 1) (Fin 1) ℝ)) (fun _ _ => 0) (fun _ => γ)
    contDiff_const (fun _ => isSymm_one) 1 1 (by norm_num) (by norm_num)
    (by
      intro θ v
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply,
        one_mul, real_inner_self_eq_norm_sq]
      exact ⟨le_rfl, le_rfl⟩)
    continuous_const
    (fun _ => ⟨0, fun _ => rfl⟩) continuous_const
    (by intro θ v; simp)
    p 1 1 PosDef.one PosDef.one
    (by
      let L : E × E →L[ℝ] E × E :=
        (ContinuousLinearMap.snd ℝ E E).prod
          (-(ContinuousLinearMap.fst ℝ E E) - ContinuousLinearMap.snd ℝ E E)
      change LocallyLipschitz (fun z : E × E =>
        (z.2, toEuclideanLin ((1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹)
          (toEuclideanLin (1 : Matrix (Fin 1) (Fin 1) ℝ) (p - z.1) -
            toEuclideanLin (1 : Matrix (Fin 1) (Fin 1) ℝ) z.2 + γ -
            toEuclideanLin (0 : Matrix (Fin 1) (Fin 1) ℝ) z.2 - γ)))
      have heq (z : E × E) :
          toEuclideanLin ((1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹)
            (toEuclideanLin (1 : Matrix (Fin 1) (Fin 1) ℝ) (p - z.1) -
              toEuclideanLin (1 : Matrix (Fin 1) (Fin 1) ℝ) z.2 + γ -
              toEuclideanLin (0 : Matrix (Fin 1) (Fin 1) ℝ) z.2 - γ) =
            p - z.1 - z.2 := by
        simp only [inv_one, Matrix.toEuclideanLin, Matrix.toLpLin_one,
          LinearMap.id_apply, map_zero, LinearMap.zero_apply, sub_zero]
        abel
      simp_rw [heq]
      have hfield : (fun z : E × E => (z.2, p - z.1 - z.2)) =
          fun z => L z + (0, p) := by
        ext z <;> simp [L, ContinuousLinearMap.prod_apply]; abel
      rw [hfield]
      exact (L.lipschitzWith.add (LipschitzWith.const (0, p))).locallyLipschitz)
  simpa only [field, energy, Matrix.toEuclideanLin, Matrix.toLpLin_one,
    LinearMap.id_apply, inv_one, map_zero, LinearMap.zero_apply, zero_sub, add_zero, sub_zero,
    real_inner_self_eq_norm_sq, norm_neg, mem_ofPred_eq, add_sub_cancel_right] using h

example (I : Set ℝ) (x : ℝ → E × E)
    (hx : ∀ t ∈ I, HasDerivWithinAt x (field (0 : E) (x t)) I t)
    (t : ℝ) (ht : t ∈ I) (hv : (x t).2 ≠ 0) :
    HasDerivWithinAt (fun s => energy (0 : E) (x s)) (-‖(x t).2‖ ^ 2) I t ∧
      -‖(x t).2‖ ^ 2 < 0 := by
  exact ⟨((robot_result 0 0).1 I x hx t ht).1,
    neg_neg_of_pos (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hv))⟩

example :
    let x₀ : E × E := (WithLp.toLp 2 (fun _ => (1 : ℝ)), 0)
    IsCompact {z : E × E | energy (0 : E) z ≤ energy (0 : E) x₀} ∧
    ∃ x : ℝ → E × E, x 0 = x₀ ∧
      (∀ t ∈ Ici 0, HasDerivWithinAt x (field (0 : E) (x t)) (Ici 0) t) ∧
      (∀ t : ℝ, 0 ≤ t → energy (0 : E) (x t) ≤ energy (0 : E) x₀) ∧
      Tendsto (fun t => (x t).1) atTop (𝓝 (0 : E)) ∧
      Tendsto (fun t => (x t).2) atTop (𝓝 (0 : E)) ∧
      ∀ (I : Set ℝ) (y : ℝ → E × E), I.OrdConnected → 0 ∈ I → y 0 = x₀ →
        (∀ t ∈ I, HasDerivWithinAt y (field (0 : E) (y t)) I t) → EqOn x y (I ∩ Ici 0) := by
  exact (robot_result 0 0).2 (WithLp.toLp 2 (fun _ => (1 : ℝ)), 0)

example :
    let p : E := WithLp.toLp 2 (fun _ => (2 : ℝ))
    let γ : E := WithLp.toLp 2 (fun _ => (3 : ℝ))
    let x₀ : E × E := (WithLp.toLp 2 (fun _ => (1 : ℝ)),
      WithLp.toLp 2 (fun _ => (1 : ℝ)))
    p ≠ 0 ∧ γ ≠ 0 ∧ x₀.1 ≠ p ∧ x₀.2 ≠ 0 ∧
    IsCompact {z : E × E | energy p z ≤ energy p x₀} ∧
    ∃ x : ℝ → E × E, x 0 = x₀ ∧
      (∀ t ∈ Ici 0, HasDerivWithinAt x (field p (x t)) (Ici 0) t) ∧
      (∀ t : ℝ, 0 ≤ t → energy p (x t) ≤ energy p x₀) ∧
      Tendsto (fun t => (x t).1) atTop (𝓝 p) ∧
      Tendsto (fun t => (x t).2) atTop (𝓝 (0 : E)) ∧
      ∀ (I : Set ℝ) (y : ℝ → E × E), I.OrdConnected → 0 ∈ I → y 0 = x₀ →
        (∀ t ∈ I, HasDerivWithinAt y (field p (y t)) I t) → EqOn x y (I ∩ Ici 0) := by
  intro p γ x₀
  refine ⟨?_, ?_, ?_, ?_, (robot_result p γ).2 x₀⟩ <;>
    intro h <;> have hc := congrArg (fun v : E => v.ofLp 0) h <;> norm_num [p, γ, x₀] at hc

end MathlibExtTest.Physics.PDGravityCompensation
