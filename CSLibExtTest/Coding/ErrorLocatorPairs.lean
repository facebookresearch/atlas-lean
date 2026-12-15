/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Coding.ErrorLocatorPairs
import CSLibExt.Coding.ReedSolomon
import Mathlib.Algebra.Field.ZMod

/-! # A one-error locator pair over the field of three elements -/

namespace Cslib.CodingTheory.ErrorLocatorPairsTests

open Polynomial ReedSolomon LinearCode

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

private abbrev Word := Fin 3 → ZMod 3

private def α : Word := ![0, 1, 2]
private def r : Word := ![2, 1, 1]
private noncomputable abbrev E := code α 2
private noncomputable abbrev C₀ := code α 1

private lemma hα : Function.Injective α := by decide

private lemma product_mem (a : Word) (ha : a ∈ E) (u : Word) (hu : u ∈ C₀) : a * u ∈ E := by
  obtain ⟨p, hp, rfl⟩ := mem_code.mp ha
  obtain ⟨s, hs, rfl⟩ := mem_code.mp hu
  refine mem_code.mpr ⟨p * s, ?_, funext fun i ↦ eval_mul⟩
  by_cases hs₀ : s = 0
  · rw [hs₀, mul_zero, degree_zero]
    exact WithBot.bot_lt_coe 2
  have hs' : s.natDegree < 1 := (natDegree_lt_iff_degree_lt hs₀).mpr hs
  have hdeg : s.degree = 0 := by rw [degree_eq_natDegree hs₀, show s.natDegree = 0 by omega]; rfl
  exact (degree_mul_le _ _).trans_lt (by simpa [hdeg] using hp)

/-- **A nonzero locator masking a genuine error.** The constant word $c=(1,1,1)$ is received as
$r=(2,1,1)$. The locator $a=(0,1,2)$ annihilates the nonzero error word $r-c$, but the two
unerased symbols still specify $c$ uniquely in the repetition code. -/
example : hammingDist r (1 : Word) = 1 ∧ α ≠ 0 ∧ r - 1 ≠ 0 ∧ α * (r - 1) = 0 ∧
    (∃ a ∈ E, a ≠ 0 ∧ ∃ b ∈ E, a * r = b) ∧
    ∀ u ∈ C₀, (α * u = α ↔ u = 1) ∧ ((∀ i, α i ≠ 0 → u i = r i) ↔ u = 1) := by
  have hc : (1 : Word) ∈ C₀ := mem_code.mpr ⟨1, by simp, funext fun i ↦ eval_one⟩
  have ha : α ∈ E := mem_code.mpr ⟨X, by simp, funext fun i ↦ eval_X⟩
  have hdE : E.minDist = 2 := minDist_code hα (by decide) (by decide)
  have hdC : C₀.minDist = 3 := minDist_code hα (by decide) (by decide)
  have hdec := errorLocatorPairs_correct E C₀ E (e := 1) product_mem
    (by rw [finrank_code hα (by decide)]; decide) (by rw [hdE]; decide)
    (by rw [hdE, hdC]; decide) hc (show hammingDist r 1 ≤ 1 by decide)
  exact ⟨by decide, by decide, by decide, by decide, hdec.1,
    (hdec.2 α ha (by decide) α ha (by decide)).2⟩

end Cslib.CodingTheory.ErrorLocatorPairsTests
