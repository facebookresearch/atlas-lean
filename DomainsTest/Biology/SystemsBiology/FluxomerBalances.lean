/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.SystemsBiology.FluxomerBalances
import Mathlib.Tactic.NormNum

/-! # Tests for fluxomer labeling and atom transitions -/

open Fluxomer

namespace FluxomerTests

noncomputable section

-- One atom from each of two pools. The outputs exchange the atoms: the product in pool
-- `false` gets the right atom, not the left atom coming from that same pool.
private def exchange : Network Unit Bool (fun _ => 1) where
  leftSize _ := 1
  rightSize _ := 1
  left _ := .pool false (.refl _)
  right _ := .pool true (.refl _)
  distinct _ p h := by cases p <;> simp_all [Source.origin]
  transition _ p := some (if p then ⟨Sum.inl, fun _ _ h => Sum.inl.inj h⟩
    else ⟨Sum.inr, fun _ _ h => Sum.inr.inj h⟩)

private def mixed : exchange.Entry := ⟨(), (fun _ => false), (fun _ => true)⟩

example : exchange.incomingMatrix false id (fun _ => true) mixed = 1 ∧
    exchange.incomingMatrix true id (fun _ => true) mixed = 0 := by
  classical
  simp [Network.incomingMatrix, Network.productLabel, mixed, exchange, Function.comp_def]

-- All-wildcard readout, no loss of rate; the opposite full-pattern selector above rejected it.
example : exchange.incomingMatrix true (fun _ => ()) () mixed = 1 := by
  classical
  simp [Network.incomingMatrix, Network.productLabel, mixed, exchange]

example : exchange.outflow (fun _ => 12) false = 12 ∧
    exchange.outflow (fun _ => 12) true = 12 := by
  classical
  simp [Network.outflow, Source.origin, exchange]

-- Unequal substrate fractions on purpose: 12 · (1/4) · (2/3) = 2.
private def mix (p : Bool) (s : Label 1) : ℝ :=
  if p then (if s 0 then 2/3 else 1/3) else (if s 0 then 3/4 else 1/4)

private theorem read_id (a : Bool → Label 1 → ℝ) (p : Bool) (t : Label 1) :
    (Source.pool (n := fun _ => 1) p (Function.Embedding.refl _)).fraction a t = a p t := by
  change FunOnFinite.map id (a p) t = a p t
  rw [FunOnFinite.map_id]
  rfl

example : exchange.fluxomer (fun _ => 12) mix mixed = 2 := by
  change 12 * (Source.pool (n := fun _ => 1) false (.refl _)).fraction mix (fun _ => false) *
    (Source.pool (n := fun _ => 1) true (.refl _)).fraction mix (fun _ => true) = 2
  rw [read_id, read_id]
  norm_num [mix]

-- A boundary fragment of width zero multiplies all rates by one, for any supplied mixture.
example (w : Convexity.StdSimplex ℝ (Label 0)) (a : Bool → Label 1 → ℝ) (t : Label 0) :
    (Source.boundary (n := fun _ => 1) w).fraction a t = 1 := by
  exact w.weights_apply_eq_one t

end

end FluxomerTests
