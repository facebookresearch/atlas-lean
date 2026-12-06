/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.SEPIAModel
import Mathlib.Tactic.Ring

/-! # Tests for the SEPIA compartmental model -/

open Domains.Biology.Epidemiology.SEPIAModel Compartment

-- With no one in the mixing population the force of infection is `0`, so `Ṡ = 0`.
example (p : Params) : forceOfInfection p (fun _ => 0) = 0 := by
  simp [forceOfInfection]

example (p : Params) : sepiaModel p (fun _ => 0) S = 0 := by
  simp [sepiaModel, forceOfInfection]

-- Infection moves individuals from `S` to `E` without changing the total.
example (p : Params) (x : Compartment → ℝ) :
    sepiaModel p x S + sepiaModel p x E = -(p.δE * x E) := by
  simp only [sepiaModel]
  ring

-- Recovery from home quarantine enters `R`: the `γQ Q` term of the corrected equation.
example (p : Params) (x : Compartment → ℝ) (hI : x I = 0) (hA : x A = 0) (hH : x H = 0) :
    sepiaModel p x R = p.γQ * x Q := by
  simp [sepiaModel, hI, hA, hH]
