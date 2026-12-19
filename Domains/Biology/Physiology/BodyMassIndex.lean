/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic

/-!
# Body mass index in metric and US units

The body mass index is the body mass divided by the square of the height. In pounds and inches,
Shah and Braverman write it as the weight divided by the square of the height, times `703`.
-/

@[expose] public section

namespace Domains.Biology.BodyMassIndex

/-- The body mass index `m / h ^ 2`, in kg/m², of a person of mass `m` kilograms and height `h`
meters.

Source: E. E. Abali, S. D. Cline, D. S. Franklin and S. M. Viselli, *Lippincott Illustrated
Reviews: Biochemistry*, 9th ed., Wolters Kluwer, 2025, Chapter 26, "Obesity", Section II.A,
"Body mass index". -/
noncomputable def bodyMassIndex (m h : ℝ) : ℝ :=
  m / h ^ 2

/-- The body mass index in US units as Shah and Braverman write it: the weight `W` in pounds
divided by the square of the height `H` in inches, times `703`.

Source: N. R. Shah and E. R. Braverman, "Measuring adiposity in patients: the utility of body
mass index (BMI), percent body fat, and leptin", PLoS ONE 7(4) (2012) e33308,
https://doi.org/10.1371/journal.pone.0033308, Introduction. -/
noncomputable def bodyMassIndexUS (W H : ℝ) : ℝ :=
  W / H ^ 2 * 703

/-- The conversion factor from inches to meters, `2.54 × 10⁻²`.

Source: National Institute of Standards and Technology, *NIST Guide to the SI*, Special
Publication 811, Appendix B.8, "Factors for units listed alphabetically",
https://www.nist.gov/pml/special-publication-811/nist-guide-si-appendix-b-conversion-factors/nist-guide-si-appendix-b8. -/
noncomputable def metersPerInch : ℝ :=
  0.0254

/-- The conversion factor from pounds (avoirdupois) to kilograms, `4.535 924 × 10⁻¹`.

Source: National Institute of Standards and Technology, *NIST Guide to the SI*, Special
Publication 811, Appendix B.8, "Factors for units listed alphabetically",
https://www.nist.gov/pml/special-publication-811/nist-guide-si-appendix-b-conversion-factors/nist-guide-si-appendix-b8. -/
noncomputable def kilogramsPerPound : ℝ :=
  0.4535924

end Domains.Biology.BodyMassIndex
