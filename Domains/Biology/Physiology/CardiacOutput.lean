/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Basic.Real.Basic

/-!
# Cardiac output

In a constant-per-beat model, the output of one ventricle per unit time is its heart rate times
its stroke volume (`cardiacOutput`).

Source: J. G. Betts et al., Anatomy and Physiology 2e (OpenStax, 2022), §19.4, "Resting Cardiac
Output", https://openstax.org/books/anatomy-and-physiology-2e/pages/19-4-cardiac-physiology.
-/

@[expose] public section

namespace MathlibExt.Biology.Physiology.CardiacOutput

/-- Cardiac output is the volume of blood pumped by one ventricle per unit time. In a
constant-per-beat model with stroke volume `s ≥ 0` in mL, the volume of each beat, and heart rate
`h ≥ 0` in beats per minute, the output of that ventricle in mL/min is `h * s`. The definition
concerns one ventricle, not the sum of left and right ventricular outputs.

Source: J. G. Betts et al., Anatomy and Physiology 2e (OpenStax, 2022), §19.4, "Resting Cardiac
Output", first three paragraphs and the worked resting-output example,
https://openstax.org/books/anatomy-and-physiology-2e/pages/19-4-cardiac-physiology. -/
def cardiacOutput (h s : ℝ) : ℝ := h * s

end MathlibExt.Biology.Physiology.CardiacOutput
