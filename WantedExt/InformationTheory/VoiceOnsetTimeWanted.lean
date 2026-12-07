/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Basic.Real.Basic

public section

namespace InformationTheory

/-- Voice onset time is a signed acoustic measurement of a word-initial stop token.
`release` and `voicingOnset` record identifiable landmarks on one time axis in milliseconds;
`none` records a missing landmark. `prevoicing` records pulsing that begins during closure
and continues through release. The straightforward cases are such prevoicing or onset at
or after release. The measurement is onset minus release: negative for lead, positive for
lag, and zero precisely for simultaneous observed landmarks. A missing release or onset
leaves the measurement unavailable. In particular, release at 120 ms and onset at 148 ms
give +28 ms, while onset at 104 ms with prevoicing gives −16 ms. The output measures the
token and does not assign a consonant category or phoneme; no speech-model fit is required.

Source: A. S. Abramson and D. H. Whalen, “Voice Onset Time (VOT) at 50”, §1.1,
“First definition”, and Figure 1. -/
def_wanted voiceOnsetTime {Token : Type*} (wordInitialStop : Token → Prop)
    (release voicingOnset : Token → Option ℝ) (prevoicing : Token → Prop) :
    { measure : {t : Token // wordInitialStop t} → Option ℝ //
      (∀ (t : {t : Token // wordInitialStop t}) (r v : ℝ)
          (hRelease : release t = some r) (hOnset : voicingOnset t = some v)
          (hCase : (v < r ∧ prevoicing t) ∨ r ≤ v),
        measure t = some (v - r) ∧
        (v - r < 0 ↔ v < r) ∧
        (measure t = some 0 ↔ v = r) ∧
        (0 < v - r ↔ r < v)) ∧
      (∀ (t : {t : Token // wordInitialStop t}) (hRelease : release t = none),
        measure t = none) ∧
      (∀ (t : {t : Token // wordInitialStop t}) (hOnset : voicingOnset t = none),
        measure t = none) }

end InformationTheory
