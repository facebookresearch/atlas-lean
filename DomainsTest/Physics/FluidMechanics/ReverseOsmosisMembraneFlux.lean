/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Physics.FluidMechanics.ReverseOsmosisMembraneFlux
import Mathlib.Tactic.NormNum

/-!
# Reverse-osmosis membrane flux checks

Check the signed flux above, at, and below the threshold. Compute both component balances
independently for a finite split, including an empty outlet, then exercise both public projections.
-/

open scoped BigOperators
open Domains.Physics.FluidMechanics

-- Permeability 6 and thickness 3 give permeance 2; the pressure excesses are 1, 0 and -1.
example : (6 / 3 : ℝ) * (5 - 4) = 2 ∧ 0 < (6 / 3 : ℝ) * (5 - 4) := by
  norm_num

example : (6 / 3 : ℝ) * (4 - 4) = 0 ∧ ¬ 0 < (6 / 3 : ℝ) * (4 - 4) := by
  norm_num

example : (6 / 3 : ℝ) * (3 - 4) = -2 ∧ (6 / 3 : ℝ) * (3 - 4) < 0 := by
  norm_num

-- Three feed contributions carry (2, 3, 5) for one component and (5, 0, 1) for the other.
private def rate (i : ℕ) (c : Bool) : ℝ :=
  if c then (if i = 0 then 2 else if i = 1 then 3 else 5)
  else (if i = 0 then 5 else if i = 1 then 0 else 1)

-- Compute the three stream totals without using the mass-balance theorem.
example : (∑ i ∈ ({0, 1, 2} : Finset ℕ), rate i true) = 10 ∧
    (∑ i ∈ ({0} : Finset ℕ), rate i true) = 2 ∧
    (∑ i ∈ ({1, 2} : Finset ℕ), rate i true) = 8 := by
  norm_num [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, rate]

example : (∑ i ∈ ({0, 1, 2} : Finset ℕ), rate i false) = 6 ∧
    (∑ i ∈ ({0} : Finset ℕ), rate i false) = 5 ∧
    (∑ i ∈ ({1, 2} : Finset ℕ), rate i false) = 1 := by
  norm_num [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, rate]

-- A closed permeate outlet carries zero; the entire feed rate is retained.
example : (∑ i ∈ ({0, 1, 2} : Finset ℕ), rate i true) = 10 ∧
    (∑ i ∈ (∅ : Finset ℕ), rate i true) = 0 := by
  norm_num [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, rate]

-- Clients: apply the public threshold and the separate balance at concrete inputs.
example : 0 < (6 / 3 : ℝ) * (5 - 4) ↔ (4 : ℝ) < 5 :=
  (reverse_osmosis_membrane_flux.{0, 0}).1 6 3 5 4 (by norm_num)

example (c : Bool) : (∑ i ∈ ({0, 1, 2} : Finset ℕ), rate i c) =
    (∑ i ∈ ({0} : Finset ℕ), rate i c) + (∑ i ∈ ({1, 2} : Finset ℕ), rate i c) :=
  reverse_osmosis_membrane_flux.2 {0, 1, 2} {0} {1, 2} (by decide) (by decide) rate c

example (c : Bool) : (∑ i ∈ ({0, 1, 2} : Finset ℕ), rate i c) =
    (∑ i ∈ ({0, 1, 2} : Finset ℕ), rate i c) + (∑ i ∈ (∅ : Finset ℕ), rate i c) :=
  reverse_osmosis_membrane_flux.2 {0, 1, 2} {0, 1, 2} ∅ (by decide) (by decide) rate c
