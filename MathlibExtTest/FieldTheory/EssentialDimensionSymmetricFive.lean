/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.FieldTheory.EssentialDimensionSymmetricFive

/-! # Tests for descent of the general quintic -/

open MathlibExt.FieldTheory.EssentialDimensionSymmetric
open MathlibExt.FieldTheory.EssentialDimensionSymmetricWanted

-- Attainment is part of the general-polynomial definition. In particular the theorem
-- supplies a descent over a genuine subfield of the original coefficient field.
example : ∃ F E : IntermediateField ℂ (rootsField 5), IsDescent 5 F E ∧ transDegNat F ≤ 2 := by
  have hn : {d : ℕ | ∃ F E : IntermediateField ℂ (rootsField 5),
      IsDescent 5 F E ∧ transDegNat F ≤ d}.Nonempty :=
    ⟨5, generalBaseField 5, ⊤, isDescent_generalBaseField 5, (transDegNat_generalBaseField 5).le⟩
  have h := Nat.sInf_mem hn
  change ∃ F E : IntermediateField ℂ (rootsField 5), IsDescent 5 F E ∧ transDegNat F ≤ edSn 5 at h
  rwa [edSn_five_wanted] at h

-- A one-parameter reparametrization cannot be a descent in the same sense.
example (F E : IntermediateField ℂ (rootsField 5)) (h : IsDescent 5 F E) : transDegNat F ≠ 1 := by
  intro hf
  have hle : edSn 5 ≤ 1 := Nat.sInf_le ⟨F, E, h, hf.le⟩
  rw [edSn_five_wanted] at hle
  omega
