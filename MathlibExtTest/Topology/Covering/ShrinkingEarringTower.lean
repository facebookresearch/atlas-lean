/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Covering.ShrinkingEarringTower

noncomputable section
open Function Topology Set EarringCircuit
namespace EarringTowerTest

example (x : Upper) : composite x = lower (upper x) := composite_at x
example : IsCoveringMap lower := lower_cover
example : IsCoveringMap upper := upper_cover
example : PathConnectedSpace Lower := lowerConnected
example : PathConnectedSpace Upper := upperConnected
example (x : Plane) : Infinite (lower ⁻¹' {x}) := lower_infinite x
example (x : Lower) : Nat.card (upper ⁻¹' {x}) = 2 := upper_sheets x
example (k : ℤ) : (marked_fibre k).val = mark k := fibre_at k
example (a : UnitAddCircle) : selector (copy (3 : ℤ) 2 a) = a := by rw [on_copy]; norm_num
example (a : UnitAddCircle) : selector (copy (2 : ℤ) 2 a) = 0 := by rw [on_copy]; norm_num
example (a : UnitAddCircle) : selector (copy (-3 : ℤ) 2 a) = 0 := by rw [on_copy]; norm_num
example (j : ℕ) (t : unitInterval) : composite (halfLift j t) = petal (j + 1) (wrap t.val) :=
  projected_half j t
example (j : ℕ) : (halfLift j 1).val.2 ≠ (halfLift j 0).val.2 := by
  have a := congrArg Prod.snd (marked_ends j).1
  have b := congrArg Prod.snd (marked_ends j).2
  exact fun e ↦ positive_half_ne_zero (b.symm.trans (e.trans a))
example : ¬IsCoveringMap composite := not_covering
example (c : C(unitInterval, Plane)) (w : Upper) (h : c 0 = composite w) :
    ∃! l : C(unitInterval, Upper), composite ∘ l = c ∧ l 0 = w := lift_unique c w h
example (U : Set Plane) (h : U ∈ 𝓝 hub) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ a : UnitAddCircle, petal n a ∈ U := small_circles h
example : LocallyPathConnectedSpace Plane := locallyConnectedPaths
example : ¬SemilocallySimplyConnectedSpace Plane := no_semilocal
example (j : ℕ) : ¬(circuit j).Homotopic (Path.refl hub) := circuit_essential j
example (j : ℕ) : IsCoveringMap (doubleProjection j) := double_cover j
example (j : ℕ) : PathConnectedSpace (Double j) := doubleConnected j
example {Z : Type*} [TopologicalSpace Z] (p : C(Z, Plane)) (hp : IsCoveringMap p)
    (w : Z) (hw : p w = hub) : ∃ j, ¬∃ f : C(Z, Double j), (doubleProjection j).comp f = p :=
  no_dominating_cover p hp w hw
example {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {p : X → Y} {q : Y → Z} (hp : IsCoveringMap p) (hq : IsCoveringMap q)
    (sp : Surjective p) (sq : Surjective q) (hfin : ∀ z, Finite (q ⁻¹' {z})) :
    IsCoveringMap (q ∘ p) := CoveringCircuit.finite_lower hp hq sp sq hfin

example (x : Plane) : ∃ k a, x = petal k a := plane_cases x
example {Z : Type*} [TopologicalSpace Z] [Nonempty Z] (p : C(Z, Plane)) (h : IsCoveringMap p) :
    ∃ j, ¬∃ f : C(Z, Double j), (doubleProjection j).comp f = p := missing_double p h
example (j : ℕ) (l : C(unitInterval, Double j)) (h : doubleProjection j ∘ l = circuit j) :
    (l 1).val.2 = (l 0).val.2 + wrap (1 / 2) := double_flip j l h
example {Z : Type*} [TopologicalSpace Z] [SimplyConnectedSpace Z] (p : C(Z, Plane)) :
    ¬IsCoveringMap p := no_simply_connected_cover p

end EarringTowerTest
