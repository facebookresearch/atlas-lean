/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.NumberField.Completion.AdicCompletionEmbedComplex

/-! Tests for `MathlibExt.NumberTheory.NumberField.Completion.AdicCompletionEmbedComplex`. -/

open IsDedekindDomain NumberField

namespace AdicCompletionEmbedComplexTest

#check @NumberField.exists_ringHom_adicCompletion_complex

/-- A number field inside `ℂ`: its completions embed into `ℂ` over it. -/
example (K : Subfield ℂ) [NumberField K] (v : HeightOneSpectrum (𝓞 K)) :
    ∃ ι : v.adicCompletion K →+* ℂ, ∀ x : K, ι (algebraMap K (v.adicCompletion K) x) = x := by
  obtain ⟨ι, hι⟩ := NumberField.exists_ringHom_adicCompletion_complex K v K.subtype
  exact ⟨ι, fun x => RingHom.congr_fun hι x⟩

end AdicCompletionEmbedComplexTest
