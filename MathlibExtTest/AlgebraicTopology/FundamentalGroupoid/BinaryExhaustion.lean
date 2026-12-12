/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.FundamentalGroupoid.BinaryExhaustion

open Set FundamentalGroup.DirectedUnion FundamentalGroup.BinaryExhaustion
open FreeGroup.CommutatorTower
open MathlibExt.Topology.HurewiczWanted.Topology.Hurewicz
open scoped commutatorElement

noncomputable section

namespace BinaryExhaustionTest
variable {X : Type} [TopologicalSpace X] (U : ℕ → Set X) (hU : Monotone U)
  (x : X) (hx : ∀ i, x ∈ U i) (e : ∀ i, FreeGroup (Labels i) ≃* At U x hx i)
  (he : ∀ i (a : Labels i), step U hU x hx i (i + 1) (Nat.le_succ i) (e i (.of a)) =
    e (i + 1) (split (FreeGroup.of a))) (ho : ∀ i, IsOpen (U i)) (hu : ⋃ i, U i = univ)

-- In the ambient group, a particular child meridian is not in the entire parent-stage
-- image. This checks the marking on the specified map, rather than an abstract group type.
include hU e he ho hu in
example (i : ℕ) (a : Labels i) :
    ambient U x hx (i + 1) (e (i + 1) (.of (a, false))) ∉ (ambient U x hx i).range := by
  rintro ⟨g, hg⟩
  obtain ⟨w, rfl⟩ := (e i).surjective g
  rw [← markedIso_leg U hU x hx e he ho hu, ← markedIso_leg U hU x hx e he ho hu] at hg
  exact strict_stages.1 i a false ⟨w, (markedIso U hU x hx e he ho hu).injective hg⟩

-- Even a nonzero power of the marked root survives in the ambient fundamental group,
-- while every integral singular 1-homology class of the space vanishes.
include hU e he ho hu in
example [PathConnectedSpace X] : ambient U x hx 0 (e 0 ((FreeGroup.of ()) ^ (7 : ℕ))) ≠ 1 ∧
    ∀ c : IntegralHomology 1 X, c = 0 := by
  refine ⟨fun hz => ?_, fun c => (survives_with_zero_H1 U hU x hx e he ho hu).2.elim _ _⟩
  have h := ambient_injective U hU x hx e he ho hu 0 (hz.trans (map_one _).symm)
  have h' := (e 0).injective (h.trans (e 0).map_one.symm)
  let count := FreeGroup.lift (fun _ : Labels 0 => Multiplicative.ofAdd (1 : ℤ))
  have z := congrArg count h'
  rw [map_pow, map_one, FreeGroup.lift_apply_of] at z
  exact (by decide : (7 : ℤ) ≠ 0) (congrArg Multiplicative.toAdd z)

end BinaryExhaustionTest
