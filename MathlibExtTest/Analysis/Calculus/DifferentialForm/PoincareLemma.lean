/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import MathlibExt.Analysis.Calculus.DifferentialForm.PoincareLemma

@[expose] public section

open Set Metric DifferentialForm
open scoped ContDiff

namespace MathlibExtTest.Analysis.Calculus.DifferentialForm.PoincareLemma

/-- Euclidean three-space. -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

-- The radial homotopy of a constant `1`-form `α` centred at `a` is the function `x ↦ α (x - a)`,
-- as a `0`-form.
example (α : Space [⋀^Fin 1]→L[ℝ] ℝ) (a x : Space) :
    radialHomotopy a (fun _ => α) x = α.curryLeft (x - a) := by
  simp [radialHomotopy]

-- The homotopy formula on the whole space, for any smooth `2`-form on `ℝ³`.
example (σ : Space → Space [⋀^Fin 2]→L[ℝ] ℝ) (hσ : ContDiff ℝ 1 σ) (a : Space) :
    extDeriv (radialHomotopy a σ) + radialHomotopy a (extDeriv σ) = σ :=
  extDeriv_radialHomotopy_add_radialHomotopy_extDeriv hσ a

-- A closed smooth `2`-form on an open ball is exact on that ball, with a smooth primitive.
example (σ : Space → Space [⋀^Fin 2]→L[ℝ] ℝ) (c : Space) (ρ : ℝ)
    (hσ : ContDiffOn ℝ ∞ σ (ball c ρ)) (hdσ : ∀ x ∈ ball c ρ, extDeriv σ x = 0) :
    ∃ η : Space → Space [⋀^Fin 1]→L[ℝ] ℝ, ContDiffOn ℝ ∞ η (ball c ρ) ∧
      ∀ x ∈ ball c ρ, extDeriv η x = σ x := by
  rcases (ball c ρ).eq_empty_or_nonempty with h | ⟨y, hy⟩
  · exact ⟨0, by simp [h], by simp [h]⟩
  · exact ((convex_ball c ρ).starConvex (mem_ball_self (pos_of_mem_ball hy))
      ).exists_contDiffOn_extDeriv_eq_of_extDeriv_eq_zero isOpen_ball le_top hσ hdσ

-- The same on the whole space, with values in an arbitrary complete normed space.
example {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    (σ : Space → Space [⋀^Fin 1]→L[ℝ] G) (hσ : ContDiff ℝ 2 σ) (hdσ : extDeriv σ = 0) :
    ∃ η : Space → Space [⋀^Fin 0]→L[ℝ] G, ContDiff ℝ 2 η ∧ extDeriv η = σ :=
  exists_contDiff_extDeriv_eq_of_extDeriv_eq_zero (by norm_num) hσ hdσ

-- Degree zero: the radial homotopy of the differential of a function recovers the function, up
-- to its value at the centre.
example (f : Space → Space [⋀^Fin 0]→L[ℝ] ℝ) (hf : ContDiff ℝ 1 f) (a x : Space) :
    radialHomotopy a (extDeriv f) x = f x - f a :=
  (starConvex_univ a).radialHomotopy_extDeriv_eq_sub isOpen_univ hf.contDiffOn (mem_univ x)

-- Smoothness of the radial homotopy on a star-shaped open set.
example (σ : Space → Space [⋀^Fin 3]→L[ℝ] ℝ) (c : Space) (ρ : ℝ) (hρ : 0 < ρ)
    (hσ : ContDiffOn ℝ ∞ σ (ball c ρ)) :
    ContDiffOn ℝ ∞ (radialHomotopy c σ) (ball c ρ) :=
  ((convex_ball c ρ).starConvex (mem_ball_self hρ)).contDiffOn_radialHomotopy isOpen_ball hσ

-- A computation: for a constant `2`-form `σ` (such as `dx ∧ dy` on the plane), the radial
-- homotopy centred at `0` is `x ↦ (1 / 2) • σ (x, ·)`; for `σ = dx ∧ dy` this is
-- `(x dy - y dx) / 2`.
example (σ : Space [⋀^Fin 2]→L[ℝ] ℝ) (x : Space) :
    radialHomotopy 0 (fun _ => σ) x = (1 / 2 : ℝ) • σ.curryLeft x := by
  simp [radialHomotopy, intervalIntegral.integral_smul_const, integral_id]

end MathlibExtTest.Analysis.Calculus.DifferentialForm.PoincareLemma
