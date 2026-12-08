/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Basic.Real.Basic

/-! # Nitrogen balance and the protein requirement -/

@[expose] public section

namespace WantedExt.Biology.NitrogenBalanceWanted

def AtRequirement (balance : ℝ → ℝ → ℝ → ℝ → ℝ) (I U F M : ℝ) : Prop :=
  balance I U F M = 0

/-- Nitrogen balance and the protein requirement are specified by a balance function
and a protein mass conversion function, with their defining conditions.
Amounts are real numbers per kilogram of body weight per day. Intake `I` and
miscellaneous loss `M` are nonnegative; no sign restriction is added for urinary
loss `U` or fecal loss `F`. Balance is intake minus total loss; the nitrogen
requirement is the intake at zero balance, expressed by `AtRequirement`.
Studies estimate that intake from a regression of individual intake and excretion
data; no particular regression model is specified here. Applying the conversion
function to that intake gives the protein requirement under the assumption that
protein contains 16% nitrogen by mass.

The conversion uses the same mass units for nitrogen and protein. The examples
start in milligrams and divide by 1000 for grams. Here "about" means absolute
error strictly below 0.005 grams; decimal literals are exact. These conditions
specify bookkeeping definitions and arithmetic, with no claim about an
individual's dietary needs or protein quality.

Sources: D. Suzuki et al., "Nitrogen requirements in healthy adults: a systematic
review and meta-analysis of nitrogen balance studies", Nutrients 17(16) (2025),
2615, abstract, Introduction, Section 2.5, and Discussion,
https://doi.org/10.3390/nu17162615;
E. E. Abali, S. D. Cline, D. S. Franklin, and S. M. Viselli,
Lippincott Illustrated Reviews: Biochemistry, 9th ed., Wolters Kluwer (2025),
Chapter 27, Section VII.B, "Nitrogen balance". -/
public def_wanted nitrogen_balance_and_protein_requirement :
    {data : (ℝ → ℝ → ℝ → ℝ → ℝ) × (ℝ → ℝ) //
      let balance := data.1
      let protein := data.2
      (∀ I U F M : ℝ, 0 ≤ I → 0 ≤ M →
        balance I U F M = I - (U + F + M) ∧
        (AtRequirement balance I U F M ↔ I = U + F + M) ∧
        (U + F + M < I → 0 < balance I U F M) ∧
        (I < U + F + M → balance I U F M < 0)) ∧
      (1 / (0.16 : ℝ) = 6.25) ∧
      (∀ N : ℝ, protein N = 6.25 * N) ∧
      (∀ N P : ℝ, 0.16 * P = N ↔ P = protein N) ∧
      (protein 105 = 656.25) ∧
      (protein 105 / 1000 = 0.65625) ∧
      (|protein 105 / 1000 - 0.66| < 0.005) ∧
      (protein 104.2 = 651.25) ∧
      (protein 104.2 / 1000 = 0.65125) ∧
      (|protein 104.2 / 1000 - 0.65| < 0.005)}

end WantedExt.Biology.NitrogenBalanceWanted
