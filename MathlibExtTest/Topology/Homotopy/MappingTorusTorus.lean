/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Topology.Homotopy.MappingTorusTorus
import MathlibExt.AlgebraicTopology.FundamentalGroupoid.PathTransportNaturality
import Mathlib.Tactic

noncomputable section
open MappingTorusPresentation FundamentalGroup Set Function
open scoped unitInterval
open MappingTorusPresentation.TorusFiber
open scoped commutatorElement
local notation "T" => UnitAddCircle × UnitAddCircle

-- The two *actual included loops* commute, regardless of the winding matrix.
example (f : C(T, T)) (h : f 0 = 0) :
    Commute (map (fiber f) 0 (fromPath (.mk (coordTurn false))))
      (map (fiber f) 0 (fromPath (.mk (coordTurn true)))) := by
  obtain ⟨E, _, mark⟩ := torus f h
  rw [← mark, ← mark]; apply Commute.map
  apply commutatorElement_eq_one_iff_commute.mp
  let R := relators fiberRel (windingWord f h)
  have eq := PresentedGroup.one_of_mem (rels := R)
    (Or.inl ⟨⁅FreeGroup.of false, FreeGroup.of true⁆, rfl, rfl⟩ :
      FreeGroup.map some ⁅FreeGroup.of false, FreeGroup.of true⁆ ∈ R)
  rw [map_commutatorElement, map_commutatorElement, FreeGroup.map.of, FreeGroup.map.of] at eq
  exact eq

-- Swapping the inputs swaps the two conjugating words. In particular the first
-- winding is not inadvertently read from the second coordinate.
private def swapMap : C(T, T) := ⟨Prod.swap, continuous_swap⟩
example (i : Bool) : windingWord swapMap rfl i = FreeGroup.of (!i) := by
  let p := coordTurn i
  have pathSwap : p.map swapMap.continuous = coordTurn (!i) := by
    apply Path.ext; funext t; cases i <;> rfl
  have h : mapOfEq swapMap rfl (fromPath (.mk p)) = fromPath (.mk (coordTurn (!i))) := by
    rw [mapOfEq_rfl]; exact congrArg (fun q : Path (0 : T) 0 ↦ fromPath (.mk q)) pathSwap
  unfold windingWord; change _ ^ AddCircle.windingNumber (map ContinuousMap.fst 0
    (mapOfEq swapMap rfl (fromPath (.mk p)))) * _ ^ AddCircle.windingNumber
      (map ContinuousMap.snd 0 (mapOfEq swapMap rfl (fromPath (.mk p)))) = _
  rw [h]; have u := coordinate_windings (!i)
  have words := congrArg (fun z : ℤ × ℤ ↦ FreeGroup.of false ^ z.1 * FreeGroup.of true ^ z.2) u
  exact words.trans (by cases i <;> simp)

end
