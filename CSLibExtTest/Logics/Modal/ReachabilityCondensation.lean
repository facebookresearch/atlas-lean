/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.Modal.ReachabilityCondensation

namespace Cslib.Modal.KripkeModel

private inductive World where
  | left | right | sink

private inductive Edge : World → World → Prop where
  | across : Edge .left .right
  | back : Edge .right .left
  | exit : Edge .right .sink

private def model : KripkeModel World Unit := ⟨⟨.left⟩, Edge, fun x _ ↦ x ≠ .sink⟩

private theorem sink_only {y : World} (reachable : Relation.ReflTransGen Edge .sink y) :
    y = .sink := by
  induction reachable with
  | refl => rfl
  | tail _ edge ih => cases ih; cases edge

private theorem agrees ⦃x y : World⦄ (xy : Relation.ReflTransGen model.rel x y)
    (yx : Relation.ReflTransGen model.rel y x) (a : Unit) :
    model.valuation x a ↔ model.valuation y a := by
  change x ≠ World.sink ↔ y ≠ World.sink
  constructor
  · intro h eq
    subst y
    exact h (sink_only yx)
  · intro h eq
    subst x
    exact h (sink_only xy)

example : model.reachabilityClass .left = model.reachabilityClass .right :=
  (model.reachabilityClass_eq_iff _ _).mpr ⟨.single Edge.across, .single Edge.back⟩

example : model.reachabilityClass .left ≠ model.reachabilityClass .sink := by
  intro eq
  have impossible := sink_only ((model.reachabilityClass_eq_iff _ _).mp eq).2
  cases impossible

private theorem left_reaches_sink : Relation.ReflTransGen model.rel .left .sink :=
  (Relation.ReflTransGen.single Edge.across).tail Edge.exit

-- The quotient edge can be lifted to a path, even though there is no original direct edge.
example : (∃ z, model.reachabilityModel.rel .left z ∧
    model.condensationProjection agrees z = model.reachabilityClass .sink) ∧
      ¬ model.rel .left .sink := by
  refine ⟨(model.condensationProjection agrees).back ?_, ?_⟩
  · exact (model.condensationRel_class_iff _ _).mpr left_reaches_sink
  · intro h
    change Edge .left .sink at h
    cases h

example : (model.condensationModel agrees).valuation (model.reachabilityClass .left) () := by
  change World.left ≠ World.sink
  intro eq
  cases eq

end Cslib.Modal.KripkeModel
