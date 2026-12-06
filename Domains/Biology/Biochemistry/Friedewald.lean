/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic

/-!
# The Friedewald estimate of LDL cholesterol

For a fasting lipid profile, write `C`, `H` and `T` for total cholesterol, HDL cholesterol
and triglycerides, each in mg/dL. A positive triglyceride-to-VLDL cholesterol ratio `r`
assigns `T / r` mg/dL to VLDL cholesterol. The Friedewald estimate uses the fixed ratio `5`.
Differences below compare two estimates, not an estimate with measured LDL cholesterol.

## References

* W. T. Friedewald, R. I. Levy and D. S. Fredrickson, *Clinical Chemistry* 18 (1972),
  499–502, https://pubmed.ncbi.nlm.nih.gov/4337382/.
* S. S. Martin et al., *JAMA* 310 (2013), 2061–2068, introduction and Methods,
  https://pmc.ncbi.nlm.nih.gov/articles/PMC4226221/.
-/

@[expose] public section

namespace Domains.Biology.Biochemistry.Friedewald

/-- **Friedewald estimate of LDL cholesterol.** For fasting total cholesterol `C`, HDL cholesterol
`H` and triglycerides `T` in mg/dL, a positive triglyceride-to-VLDL cholesterol ratio `r` gives
an LDL cholesterol estimate `C - H - T / r` in mg/dL. The Friedewald estimate is the default case
`r = 5`: one fifth of the triglycerides estimates VLDL cholesterol. -/
noncomputable def ldlEstimate (C H T : ℝ) (r : Set.Ioi (0 : ℝ) := ⟨5, Nat.ofNat_pos⟩) : ℝ :=
  C - H - T / r.val

/-- **Difference from the fixed-ratio estimate.** For triglycerides `T` and a positive ratio `r`,
the estimate at `r` minus the estimate at five is `T * (1 / 5 - 1 / r)`. -/
theorem sub_friedewald (C H T : ℝ) (r : Set.Ioi (0 : ℝ)) :
    ldlEstimate C H T r - ldlEstimate C H T = T * (1 / 5 - 1 / r.val) := by
  simp only [ldlEstimate, mul_sub, div_eq_mul_inv, one_mul]
  exact sub_sub_sub_cancel_left ..

/-- **Increasing the ratio increases the estimate.** With total cholesterol `C` and HDL cholesterol
`H` fixed and triglycerides `T > 0`, the estimate is strictly increasing in the positive ratio. -/
theorem strictMono_ratio (C H : ℝ) {T : ℝ} (hT : 0 < T) :
    StrictMono (fun r : Set.Ioi (0 : ℝ) ↦ ldlEstimate C H T r) := by
  intro r s hrs
  exact sub_lt_sub_left (div_lt_div_of_pos_left hT r.property hrs) (C - H)

/-- **Growth of the gap with triglycerides.** For fixed total and HDL cholesterol and a ratio
above five, the estimate at that ratio minus the Friedewald estimate is strictly increasing
as a function of triglycerides. -/
theorem strictMono_gap (C H : ℝ) {r : Set.Ioi (0 : ℝ)} (hr : 5 < r.val) :
    StrictMono (fun T : ℝ ↦ ldlEstimate C H T r - ldlEstimate C H T) := by
  intro a b hab
  simp only [sub_friedewald]
  exact mul_lt_mul_of_pos_right hab (sub_pos.mpr (one_div_lt_one_div_of_lt Nat.ofNat_pos hr))

end Domains.Biology.Biochemistry.Friedewald
