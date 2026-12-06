/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.TheoryOfComputation.SubshiftForbiddenPatterns

/-!
# Tests for forbidden-pattern representation

The Boolean subshift over the integers forbidding two adjacent `true` symbols
admits an isolated `true` cell and excludes an adjacent pair. Both directions of
its representation by all non-appearing patterns are exercised.

Source: T. Ceccherini-Silberstein and M. Coornaert, *The Garden of Eden theorem:
old and new*, arXiv:1707.08898v2, §2.6.
-/

namespace MathlibExtTest.TheoryOfComputation.SubshiftForbiddenPatterns

open SymbolicDynamics.FullShift
open MathlibExt.TheoryOfComputation.SubshiftForbiddenPatternsWanted

local instance : TopologicalSpace Bool := ⊥
local instance : DiscreteTopology Bool := ⟨rfl⟩
local instance : Countable (Multiplicative ℤ) := inferInstanceAs (Countable ℤ)

private abbrev step : Multiplicative ℤ := Multiplicative.ofAdd 1

private noncomputable def adjacent : Pattern Bool (Multiplicative ℤ) :=
  Pattern.fromConfig (fun _ => true) {1, step}

private noncomputable def goldenMean : MulSubshift Bool (Multiplicative ℤ) :=
  MulSubshift.ofForbidden {adjacent}

private def isolatedTrue (g : Multiplicative ℤ) : Bool := decide (g = 1)

private def adjacentTrue (g : Multiplicative ℤ) : Bool := decide (g = 1 ∨ g = step)

private noncomputable def reconstructed : MulSubshift Bool (Multiplicative ℤ) :=
  MulSubshift.ofForbidden
    {p : Pattern Bool (Multiplicative ℤ) |
      ∀ x ∈ goldenMean.carrier, ∀ g, mulShift g x ∉ cylinder p.support p.config}

private theorem isolatedTrue_mem : isolatedTrue ∈ reconstructed.carrier := by
  rw [reconstructed, ← subshift_eq_ofForbidden_notAppearing goldenMean]
  intro p hp g h
  have hp' : p = adjacent := by simpa using hp
  subst p
  have h₀ := h 1 (by simp [adjacent, Pattern.fromConfig])
  have h₁ := h step (by simp [adjacent, Pattern.fromConfig])
  have hg : g = 1 := by
    simpa [isolatedTrue, adjacent, Pattern.fromConfig] using h₀
  have hgstep : g * step = 1 := by
    simpa [isolatedTrue, adjacent, Pattern.fromConfig] using h₁
  apply (by decide : step ≠ 1)
  rwa [hg, one_mul] at hgstep

private theorem adjacentTrue_not_mem : adjacentTrue ∉ reconstructed.carrier := by
  rw [reconstructed, ← subshift_eq_ofForbidden_notAppearing goldenMean]
  intro h
  apply h adjacent (by simp) 1
  intro i hi
  change i ∈ ({1, step} : Finset (Multiplicative ℤ)) at hi
  have hi' : i = 1 ∨ i = step := by simpa using hi
  simp [adjacentTrue, adjacent, Pattern.fromConfig, hi']

end MathlibExtTest.TheoryOfComputation.SubshiftForbiddenPatterns
