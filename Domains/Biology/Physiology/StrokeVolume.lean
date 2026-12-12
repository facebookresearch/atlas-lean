/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Basic.Real.Basic

/-!
# Stroke volume

The stroke volume `WantedExt.Biology.StrokeVolumeWanted.strokeVolume` of one ventricle in one
beat: the end-diastolic volume minus the end-systolic volume, bundled with that formula. The
declaration keeps the full name under which it was stated as a wanted definition, so its page stays
linked.
-/

@[expose] public section

namespace WantedExt.Biology.StrokeVolumeWanted

/-- Stroke volume is the volume of blood ejected by one ventricle in one beat.
For end-diastolic volume `V_d` at the end of filling and end-systolic volume `V_s`
after contraction, with `0 ≤ V_s ≤ V_d`, it is `V_d - V_s`. Inputs and output are
numerical volumes in milliliters, not flow rates. Equal volumes give zero stroke
volume; end-diastolic volume 130 mL and end-systolic volume 60 mL give 70 mL.

Source: J. G. Betts et al., Anatomy and Physiology 2e (OpenStax, 2022),
§19.3, "Ventricular Systole", and §19.4, "Resting Cardiac Output":
https://openstax.org/books/anatomy-and-physiology-2e/pages/19-3-cardiac-cycle
https://openstax.org/books/anatomy-and-physiology-2e/pages/19-4-cardiac-physiology. -/
@[nolint unusedArguments]
def strokeVolume (V_d V_s : ℝ) (hV_s : 0 ≤ V_s) (hV_sV_d : V_s ≤ V_d) :
    { SV : ℝ // SV = V_d - V_s } :=
  ⟨V_d - V_s, rfl⟩

end WantedExt.Biology.StrokeVolumeWanted
