/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.Defs

/-!
# Detection and guessing in old–new recognition memory
-/

@[expose] public section

namespace WantedExt.Biology.DetectionAndGuessingWanted

/-- Detection and guessing in the symmetric two-high-threshold model of old–new recognition.
The same detection probability `D ∈ [0, 1]` applies to studied and unstudied items. Detection
always gives the correct response; otherwise an observer answers “old” with probability
`g ∈ [0, 1]`, independent of item status. The branch equations `hH` and `hF` specify the model,
rather than a general recognition process. They imply `D = H - F` and, for `D < 1`,
`g = F / (1 - D)`. At `D = 1`, the rates are `(1, 0)` for every admissible guessing probability,
so guessing is not identifiable. Population rates with `H < F` cannot satisfy this model.

Source: H. Hill and S. Windmann, “Examining Event-Related Potential (ERP) Correlates of Decision
Bias in Recognition Memory Judgments”, PLoS ONE 9(9) (2014), e106411, Fig. 1, two-high-threshold
branch equations [1]–[2] and their inversion, https://doi.org/10.1371/journal.pone.0106411. -/
public theorem_wanted detection_and_guessing (D g H F : ℝ)
    (hD : D ∈ Set.Icc (0 : ℝ) 1) (hg : g ∈ Set.Icc (0 : ℝ) 1)
    (hH : H = D + (1 - D) * g) (hF : F = (1 - D) * g) :
    D = H - F ∧
      (D < 1 → g = F / (1 - D)) ∧
      (D = 1 → H = 1 ∧ F = 0 ∧
        ∀ g' ∈ Set.Icc (0 : ℝ) 1, H = D + (1 - D) * g' ∧ F = (1 - D) * g') ∧
      ¬ H < F

end WantedExt.Biology.DetectionAndGuessingWanted
