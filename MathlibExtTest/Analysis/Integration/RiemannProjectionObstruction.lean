/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Integration.RiemannProjectionObstruction
import Mathlib.Analysis.Calculus.ContDiff.Basic

open Set BoxIntegral RiemannProjectionObstruction
open scoped ContDiff

local notation "Plane" => (Fin 2 → ℝ)
local notation "Q" => (Box.mk (ι := Fin 2) 0 1 (fun _ => zero_lt_one))
local notation "RI" => IntegrationParams.Riemann
local notation "vol" => BoxAdditiveMap.volume

-- Lebl II, Exercise 10.4.8(a), p. 122, with the inverse and both open neighborhoods explicit.
example {I J : Box (Fin 2)} {U V : Set Plane} {g h : Plane → Plane} {f : Plane → ℝ}
    (_hU : IsOpen U) (_hV : IsOpen V) (hI : Box.Icc I ⊆ U) (hJ : Box.Icc J ⊆ V)
    (hg : ContDiffOn ℝ 1 g U) (hh : ContDiffOn ℝ 1 h V) (_hbij : BijOn g U V)
    (hinv : LeftInvOn h g U) (hm : MapsTo g (Box.Icc I) (Box.Icc J))
    (hf : BoxIntegral.Integrable J RI f vol) : BoxIntegral.Integrable I RI (f ∘ g) vol :=
  integrable_comp_of_left_inverse hf (hg.continuousOn.mono hI) hm
    (fun _ hx => hinv (hI hx)) ((hh.differentiableOn one_ne_zero).mono hJ)

-- A bounded trace that changes sign can survive projection even though the square integral is zero.
example : let u := fun x : ℝ => if 0 ≤ x then (1 : ℝ) else -1
    let F := ({z : Plane | z 1 = 0}).indicator (fun z => u (z 0))
    HasIntegral Q RI F vol 0 ∧ F ![-1, 0] = -1 ∧ F ![1, 0] = 1 := by
  intro u F
  obtain ⟨h, hp⟩ := bounded_face_trace (u := u) ⟨1, fun x => by
    by_cases hx : 0 ≤ x <;> simp [u, hx]⟩
  refine ⟨h, ?_, ?_⟩
  · change ({z : Plane | z 1 = 0}).indicator (fun z => u (z 0)) ![-1, 0] = -1
    rw [indicator_of_mem (by norm_num : (![-1, 0] : Plane) ∈ {z : Plane | z 1 = 0})]; norm_num [u]
  · change ({z : Plane | z 1 = 0}).indicator (fun z => u (z 0)) ![1, 0] = 1
    rw [indicator_of_mem (by norm_num : (![1, 0] : Plane) ∈ {z : Plane | z 1 = 0})]; norm_num [u]

-- The failure is nonexistence of *every* putative tagged integral, not just an unexpected value.
example : ∃ F : Plane → ℝ, HasIntegral Q RI F vol 0 ∧ ∀ v : ℝ,
    ¬ HasIntegral Q RI (F ∘ fun z => Function.update z (1 : Fin 2) 0) vol v := by
  obtain ⟨-, -, -, F, hF, hn⟩ := noninjective_projection
  exact ⟨F, hF, fun _ h => hn h.integrable⟩
