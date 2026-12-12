/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Dynamics.LiftedLotkaVolterraAutocatalator
import Mathlib.Tactic.NormNum

/-! # Tests for the lifted Lotka–Volterra–Autocatalator model

* The discriminant, the equilibrium and the parameters at a ratio, at sample rates.
* On the class `z = y + C`, the first two components of the lifted field are the planar field.
* The lift of `(v, w)`, the coordinate change, and membership in the classes.
* The trace vanishes at the ratio `1`; the trace and the determinant at the ratio `2`.
* The planar field vanishes at the equilibrium `(2/3, 1/12)` of the sample rates, which lies on
  the orbit at height `0`.
* The Volterra function has its closed form.
-/

namespace DomainsTest.Biology.Dynamics.LiftedLotkaVolterraAutocatalator

open Domains.Biology.Dynamics.LiftedLotkaVolterraAutocatalator

example : (⟨1, 2, 3, 4⟩ : Params).delta = 1 := by
  norm_num [Params.delta]

example : (⟨1, 2, 3, 4⟩ : Params).equilibrium 1 = (2 / 3, 1 / 12) := by
  norm_num [Params.equilibrium, Params.delta]

example : ((⟨1, 2, 3, 4⟩ : Params).atRatio 3).κ₃ = 1 := by
  norm_num [Params.atRatio]

example (p : Params) (C : ℝ) (q : ℝ × ℝ) :
    ((p.liftedField (q.1, q.2, q.2 + C)).1, (p.liftedField (q.1, q.2, q.2 + C)).2.1) =
      p.planarField C q := by
  simp [Params.liftedField, Params.planarField]

example : liftCoordinates 1 (2, 4) = (1 / 4, 1 / 2, 3 / 2) := by
  norm_num [liftCoordinates]

example : coordinates (2, 6) = (3, 1 / 2) := by
  norm_num [coordinates]

example : ((1, 1) : ℝ × ℝ) ∈ originalClass 0 := by
  norm_num [originalClass]

example : ((1, 2) : ℝ × ℝ) ∉ positiveClass (-1) := by
  norm_num [positiveClass]

example (p : Params) : p.traceAtRatio 1 = 0 := by
  simp [Params.traceAtRatio]

example : (⟨1, 2, 3, 4⟩ : Params).traceAtRatio 2 = 1 := by
  norm_num [Params.traceAtRatio]

example : (⟨1, 2, 3, 4⟩ : Params).detAtRatio 2 = 4 := by
  norm_num [Params.detAtRatio]

example : (⟨1, 2, 3, 4⟩ : Params).field 1 (2 / 3, 1 / 12) = (0, 0) := by
  norm_num [Params.field]

example (p : Params) (C : ℝ) (q : ℝ × ℝ) :
    p.volterra C q = p.κ₂ * (q.1 - (p.equilibrium C).1 * Real.log q.1) +
      p.κ₃ * C * (q.2 - (p.equilibrium C).2 * Real.log q.2) := by
  simp only [Params.volterra, MathlibExt.Biology.Dynamics.LotkaVolterra.firstIntegral]
  ring

example : liftCoordinates 1 (2 / 3, 1 / 12) ∈ (⟨1, 2, 3, 4⟩ : Params).orbit 1 0 := by
  have he : (⟨1, 2, 3, 4⟩ : Params).equilibrium 1 = (2 / 3, 1 / 12) := by
    norm_num [Params.equilibrium, Params.delta]
  refine ⟨(2 / 3, 1 / 12), ⟨by norm_num [positiveClass], ?_⟩, rfl⟩
  rw [he, add_zero]

end DomainsTest.Biology.Dynamics.LiftedLotkaVolterraAutocatalator
