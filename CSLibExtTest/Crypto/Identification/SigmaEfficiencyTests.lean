/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.Identification.SigmaEfficiency
/-! Tests for the efficient and computational notions for Sigma protocols. -/

namespace Cslib.Crypto.Identification.SigmaProtocol.EfficiencyTests

open Cslib.Crypto.Framework Cslib.Turing MetaMathlibExt MetaMathlibExt.BitstringEncoding

section Single

variable {X W K Cm Ch Z : Type*} (P : SigmaProtocol X W K Cm Ch Z)

-- Strong special soundness implies special soundness with the same extractor.
example {ext : X → Cm → Ch → Z → Ch → Z → W} (h : P.StrongSpecialSound ext) :
    P.SpecialSound ext :=
  fun x a e z e' z' he h₁ h₂ => h x a e z e' z' (fun hz => he (Prod.ext_iff.mp hz).1) h₁ h₂

-- Strong special soundness also extracts from two accepting responses to the same challenge.
example {ext : X → Cm → Ch → Z → Ch → Z → W} (h : P.StrongSpecialSound ext) {x : X} {a : Cm}
    {e : Ch} {z z' : Z} (hz : z ≠ z') (h₁ : P.verify x a e z = true)
    (h₂ : P.verify x a e z' = true) : P.Rel x (ext x a e z e z') :=
  h x a e z e z' (fun hzz => hz (Prod.ext_iff.mp hzz).2) h₁ h₂

-- So with strong special soundness, a statement without witnesses has unique responses.
example {ext : X → Cm → Ch → Z → Ch → Z → W} (h : P.StrongSpecialSound ext)
    (hno : ∀ x w, ¬ P.Rel x w) : P.UniqueResponses := by
  intro x a e z z' h₁ h₂
  by_contra hz
  exact hno x _ (h x a e z e z' (fun hzz => hz (Prod.ext_iff.mp hzz).2) h₁ h₂)

end Single

-- A verifier that accepts every response does not have unique responses once there are two.
example : ¬ (⟨fun _ _ => True, fun _ _ _ => (), fun _ _ _ _ => false, fun _ _ _ _ => true⟩ :
    SigmaProtocol Unit Unit Unit Unit Unit Bool).UniqueResponses :=
  fun h => Bool.false_ne_true (h () () () false true rfl rfl)

-- A verifier that accepts only the response `f x a e` has unique responses.
example {X W K Cm Ch Z : Type*} [DecidableEq Z] (commit : X → W → K → Cm)
    (respond : X → W → K → Ch → Z) (f : X → Cm → Ch → Z) :
    (⟨fun _ _ => True, commit, respond, fun x a e z => decide (z = f x a e)⟩ :
      SigmaProtocol X W K Cm Ch Z).UniqueResponses := by
  intro x a e z z' h₁ h₂
  simp only [decide_eq_true_eq] at h₁ h₂
  rw [h₁, h₂]

section Family

variable {X W K Cm Ch Z : ℕ → Type} [∀ n, BitstringEncoding (X n)]
  [∀ n, BitstringEncoding (Cm n)] [∀ n, BitstringEncoding (Ch n)]
  [∀ n, BitstringEncoding (Z n)] [∀ n, Fintype (K n)]
  [∀ n, Nonempty (K n)] (P : (n : ℕ) → SigmaProtocol (X n) (W n) (K n) (Cm n) (Ch n) (Z n))

-- With error `0`, the machine's output has exactly the law of the encoded honest conversation.
example (hP : EfficientSpecialHVZK P 0) :
    ∃ (k s : ℕ) (M : RandomTapeTM k s) (h : M.IsPPT), ∀ n x w, (P n).Rel x w → ∀ e,
      ((P n).challengeTranscript x w e).map bitEncode =
        M.outputLaw h (bitEncode (unary n, x, e)) := by
  obtain ⟨k, s, M, h, H⟩ := hP
  refine ⟨k, s, M, h, fun n x w hR e => PMF.ext fun l => ?_⟩
  have hl := H n x w hR e fun y => decide (y = l)
  generalize ((P n).challengeTranscript x w e).map bitEncode = μ at hl ⊢
  generalize M.outputLaw h (bitEncode (unary n, x, e)) = ν at hl ⊢
  rw [Pi.zero_apply, advantage, abs_nonpos_iff, sub_eq_zero, winProb, winProb] at hl
  simp only [PMF.map_apply] at hl
  simp at hl
  exact (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp hl

-- A negligible error gives computational special HVZK against every class of distinguishers,
-- for instance against all distinguisher families.
example {δ : ℕ → ℝ} (hδ : NegligibleAdv δ) (h : EfficientSpecialHVZK P δ) :
    ComputationalSpecialHVZK P (fun _ => Bool) fun _ => True :=
  h.computationalSpecialHVZK P hδ _ _

end Family

end Cslib.Crypto.Identification.SigmaProtocol.EfficiencyTests
