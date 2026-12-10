/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Basic.Real.Basic

/-! # Voice onset time for word-initial stops -/

@[expose] public section

namespace InformationTheory

/-- **Voice onset time.** For a word-initial stop, record the release time $r$ and the onset of
glottal pulsing $v$ in milliseconds on the same time axis. If either landmark is missing, return
no measurement. When both are observed, return $v-r$: it is negative for a voicing lead, zero
for simultaneous landmarks and positive for a lag. The prevoicing condition identifies the
source's straightforward lead case (pulsing continues through release); the subtraction of the
two measured times itself does not require this condition.

Source: A. S. Abramson and D. H. Whalen, [*Voice Onset Time (VOT) at
50*](https://pmc.ncbi.nlm.nih.gov/articles/PMC5665574/), *Journal of Phonetics* 63 (2017),
§1.1 and Figure 1, for the signed interval between identifiable landmarks. -/
noncomputable def voiceOnsetTime {Token : Type*} (wordInitialStop : Token → Prop)
    (release voicingOnset : Token → Option ℝ) (prevoicing : Token → Prop) :
    { measure : {t : Token // wordInitialStop t} → Option ℝ //
      (∀ (t : {t : Token // wordInitialStop t}) (r v : ℝ)
          (_hRelease : release t = some r) (_hOnset : voicingOnset t = some v)
          (_hCase : (v < r ∧ prevoicing t) ∨ r ≤ v),
        measure t = some (v - r) ∧
        (v - r < 0 ↔ v < r) ∧
        (measure t = some 0 ↔ v = r) ∧
        (0 < v - r ↔ r < v)) ∧
      (∀ (t : {t : Token // wordInitialStop t}) (_hRelease : release t = none),
        measure t = none) ∧
      (∀ (t : {t : Token // wordInitialStop t}) (_hOnset : voicingOnset t = none),
        measure t = none) } := by
  refine ⟨fun t ↦ (release t).bind fun r ↦ (voicingOnset t).map fun v ↦ v - r, ?_, ?_, ?_⟩
  · intro t r v hr hv _
    simp [hr, hv, sub_neg, sub_pos, sub_eq_zero]
  · intro t hr
    simp [hr]
  · intro t hv
    cases release t <;> simp [hv]

end InformationTheory
