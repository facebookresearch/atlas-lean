/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.KalmansonResistance
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

@[expose] public section

open EndpointMapMultigraph Matrix
open scoped unitInterval

namespace KalmansonResistanceTest

-- The four sides of the square need not be supplied in any particular orientation internally.
example {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (l r : E → V) {w : E → ℝ} (hw : ∀ e, 0 < w e) (conn : (underlyingGraph l r).Connected)
    (D : (underlyingGraph l r).SquareDrawing) {v : Fin 4 → V}
    (h₀ : (D.point (v 0)).1 = 0) (h₁ : (D.point (v 1)).2 = 0)
    (h₂ : (D.point (v 2)).1 = 1) (h₃ : (D.point (v 3)).2 = 1) :
    let R := effectiveResistance l r w
    R (v 0) (v 3) + R (v 1) (v 2) ≤ R (v 0) (v 2) + R (v 1) (v 3) :=
  (le_max_right ..).trans (effectiveResistance_kalmanson l r hw conn D h₀ h₁ h₂ h₃)

-- The metric on a connected graph uses exactly the existing effective resistance.
example {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (l r : E → V) {w : E → ℝ} (hw : ∀ e, 0 < w e) (conn : (underlyingGraph l r).Connected)
    (a b : V) : (effectiveResistanceMetricSpace l r hw conn).dist a b =
      effectiveResistance l r w a b := rfl

-- On the unit-conductance square an opposite pair has resistance 1, an adjacent pair 3/4.
private abbrev next : Fin 4 → Fin 4 := ![1, 2, 3, 0]

private lemma voltage {s t : Fin 4} (hne : s ≠ t) (f : Fin 4 → ℝ)
    (hf : laplacian id next (fun _ => 1) *ᵥ f = Pi.single s 1 - Pi.single t 1) :
    effectiveResistance id next (fun _ => 1) s t = f s - f t :=
  (effectiveResistance_eq_sub_of_laplacian_mulVec id next (fun _ => zero_le_one) hne hf).1

example : effectiveResistance id next (fun _ => 1) 0 2 = 1 := by
  convert voltage (s := 0) (t := 2) (by decide) ![1, 1 / 2, 0, 1 / 2] ?_ using 1
  · norm_num
  · funext i; fin_cases i <;>
      norm_num [laplacian, orientedIncidence, Matrix.mulVec, dotProduct, Matrix.mul_apply,
        Matrix.diagonal, Fin.sum_univ_four, next, Pi.single_apply, -Matrix.transpose_of]

example : effectiveResistance id next (fun _ => 1) 0 1 = 3 / 4 := by
  convert voltage (s := 0) (t := 1) (by decide) ![3 / 4, 0, 1 / 4, 1 / 2] ?_ using 1
  · norm_num
  · funext i; fin_cases i <;>
      norm_num [laplacian, orientedIncidence, Matrix.mulVec, dotProduct, Matrix.mul_apply,
        Matrix.diagonal, Fin.sum_univ_four, next, Pi.single_apply, -Matrix.transpose_of]

end KalmansonResistanceTest
