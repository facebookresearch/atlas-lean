/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import PhyslibExt.Mechanics.PoinsotPeriodicity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# Regular Euler orbits in physical time

The two off-axis points have squared momentum 25 and lie on opposite sides of the
critical energy. In both cases the full theorem gives an orbit with positive period.
The assertion for arbitrary solutions is also tested on the negative major-axis side.
-/

open Mechanics.Poinsot Set

namespace PhyslibExtTest.Mechanics.PoinsotPeriodicity

private noncomputable def J : Fin 3 → ℝ := ![1, 3 / 2, 3]

example (i : Fin 2) :
    let L : Fin 3 → ℝ := if i = 0 then ![4, 0, 3] else ![3, 0, -4]
    ∃ γ : ℝ → Fin 3 → ℝ, γ 0 = L ∧ IsIntegralCurve γ (fun _ => momentumField J) ∧
      range γ = connectedComponentIn (momentumPolhode J 5 (momentumEnergy J L)) L ∧
      ∃ τ : ℝ, 0 < τ ∧ Function.Periodic γ τ := by
  intro L
  have h : L ∈ region J 5 i i := by
    fin_cases i <;> norm_num [L, J, region, momentumSphere, momentumEnergy, axis, sign,
      dotProduct, Fin.sum_univ_three]
  have ne : L ≠ axisPoint 5 i i := by
    intro eq
    have e := congrFun eq (if i = 0 then 2 else 0)
    fin_cases i <;> norm_num [L, axisPoint, axis, sign] at e
  have full := _root_.WantedExt.Physics.torqueFree_polhode 1 (3 / 2) 3
    (by norm_num) (by norm_num) (by norm_num)
  have strict := full.2.2.2 (by norm_num) (by norm_num) 5 (by norm_num)
  have reg := strict.2.2.2.2.2.2.2.2 i i L h ne
  obtain ⟨γ, init, ode, ran⟩ := reg.2.2.2.2.1
  exact ⟨γ, init, ode, ran, (reg.2.2.2.2.2 γ init ode).2⟩

example (γ : ℝ → Fin 3 → ℝ) (init : γ 0 = ![3, 0, -4])
    (ode : IsIntegralCurve γ (fun _ => momentumField J)) :
    (∃ τ : ℝ, 0 < τ ∧ γ τ = ![3, 0, -4]) ∧ ∀ t : ℝ, γ t 2 < 0 := by
  have h : ![3, 0, -4] ∈ region J 5 1 1 := by
    norm_num [J, region, momentumSphere, momentumEnergy, axis, sign, dotProduct, Fin.sum_univ_three]
  have ne : ![(3 : ℝ), 0, -4] ≠ axisPoint 5 1 1 := by
    intro eq
    have e := congrFun eq 0
    norm_num [axisPoint, axis] at e
  obtain ⟨ran, τ, pos, per⟩ := (regular_orbits (a := 1) (b := 3 / 2) (c := 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) h ne).2 γ init ode
  refine ⟨⟨τ, pos, ?_⟩, fun t => ?_⟩
  · simpa only [zero_add, init] using per 0
  · have mem := mem_range_self (f := γ) t
    rw [ran] at mem
    have g := regular_geometry (a := 1) (b := 3 / 2) (c := 3)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) h ne
    simpa [axis, sign] using (g.2.1 mem).2.1

end PhyslibExtTest.Mechanics.PoinsotPeriodicity
