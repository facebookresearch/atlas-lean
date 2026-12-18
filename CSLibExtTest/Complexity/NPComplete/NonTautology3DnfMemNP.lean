/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.NonTautology3DnfMemNP

/-!
# NON-TAUTOLOGY OF 3DNF NP membership tests

The tests decide an expression that an assignment makes false, a tautology, an expression with no
disjunct, a disjunct of two literals, a literal outside `u₀, …, u_{n-1}` and an undecodable bit
string, and they extract the verifier that NP membership provides.
-/

namespace CSLibExtTest.Complexity.NPComplete.NonTautology3DnfMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.NonTautology3Dnf
open MetaMathlibExt.Complexity.KeyTheorems.KarpLuby (dnfSat)

-- `E = (u₀ ∧ u₁ ∧ u₀) ∨ (¬u₀ ∧ u₁ ∧ u₁)` over `u₀, u₁` is false when `u₁` is false.
private def falsifiable : NonTautology3DnfInstance :=
  (2, [[(0, true), (1, true), (0, true)], [(0, false), (1, true), (1, true)]])

private theorem falsifiable_accepted : nonTautology3DnfDec (bitEncode falsifiable) = true := by
  classical
  simp only [nonTautology3DnfDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by unfold WellFormed falsifiable; decide, fun _ => false, ?_⟩
  unfold dnfSat falsifiable
  decide

-- `E = (u₀ ∧ u₀ ∧ u₀) ∨ (¬u₀ ∧ ¬u₀ ∧ ¬u₀)` is a tautology.
private def tautology : NonTautology3DnfInstance :=
  (1, [[(0, true), (0, true), (0, true)], [(0, false), (0, false), (0, false)]])

private theorem tautology_rejected : nonTautology3DnfDec (bitEncode tautology) = false := by
  classical
  simp only [nonTautology3DnfDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, σ, h⟩
  apply h
  cases hσ : σ 0
  · exact ⟨[(0, false), (0, false), (0, false)], by simp [tautology], by simp [hσ]⟩
  · exact ⟨[(0, true), (0, true), (0, true)], by simp [tautology], by simp [hσ]⟩

-- An expression with no disjunct is malformed.
example : nonTautology3DnfDec (bitEncode ((2, []) : NonTautology3DnfInstance)) = false := by
  classical
  simp [nonTautology3DnfDec, WellFormed]

-- A disjunct of two literals is malformed.
example : nonTautology3DnfDec
    (bitEncode ((2, [[(0, true), (1, false)]]) : NonTautology3DnfInstance)) = false := by
  classical
  simp [nonTautology3DnfDec, WellFormed]

-- A literal naming `u₂` over `u₀, u₁` is malformed.
example : nonTautology3DnfDec
    (bitEncode ((2, [[(0, true), (1, false), (2, true)]]) : NonTautology3DnfInstance)) =
      false := by
  classical
  simp only [nonTautology3DnfDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  exact fun h => absurd h.1 (by unfold WellFormed; decide)

example : nonTautology3DnfDec [true] = false := by
  have hd : bitDecode (α := NonTautology3DnfInstance) [true] = none := rfl
  simp [nonTautology3DnfDec, hd]

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode falsifiable).length ∧
      R (bitEncode falsifiable, w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode tautology).length →
      R (bitEncode tautology, w) = false) := by
  obtain ⟨p, R, hR, h⟩ := nonTautology3Dnf_mem_NP
  refine ⟨p, R, hR, (h _).mp falsifiable_accepted, fun w hw => ?_⟩
  cases hr : R (bitEncode tautology, w) with
  | false => rfl
  | true =>
    have ha := (h _).mpr ⟨w, hw, hr⟩
    rw [tautology_rejected] at ha
    contradiction

end CSLibExtTest.Complexity.NPComplete.NonTautology3DnfMemNP
