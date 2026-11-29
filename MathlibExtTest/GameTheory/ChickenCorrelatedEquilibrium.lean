/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.ChickenCorrelatedEquilibrium

import Mathlib.Tactic

open MathlibExt.GameTheory.CorrelatedEquilibrium
open Convexity (StdSimplex)
open MathlibExt.GameTheory.MixedNashExistence (IsMixedNash)

/-- Hart's distribution is a correlated equilibrium of Chicken (first half of the
separation theorem). -/
example : IsCorrelatedEq chickenCost chickenCE 0 :=
  chickenCE_separates_mixedNash.1

/-- No Nash outcome distribution of Chicken equals `chickenCE`: the separating
functional vanishes on the former and is positive on the latter. -/
example (σ : Fin 2 → StdSimplex ℝ (Fin 2))
    (hσ : IsMixedNash (fun i s => -chickenCost i s) σ) :
    productDist (fun i => (σ i).weights) ≠ chickenCE := by
  obtain ⟨-, L, hpos, hzero⟩ := chickenCE_separates_mixedNash
  intro h
  rw [← h] at hpos
  rw [hzero σ hσ] at hpos
  exact lt_irrefl 0 hpos

#print axioms chickenCE_separates_mixedNash
