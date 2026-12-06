/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Basic.Real.Basic

/-! # Friedewald estimate of LDL cholesterol -/

@[expose] public section

namespace WantedExt.Biology.FriedewaldEstimateWanted

/-- The generalized LDL cholesterol estimate for total cholesterol `C`, HDL cholesterol `H`,
and triacylglycerol (triglyceride) concentration `T` in a fasting plasma or serum sample,
all in mg/dL, is `C - H - T / r`, where `r > 0` is the assumed triacylglycerol-to-cholesterol
ratio in VLDL. The term `T / r` estimates VLDL cholesterol in mg/dL.

At `r = 5`, this is the Friedewald estimate `C - H - T / 5`; its VLDL cholesterol estimate
`T / 5` assumes a 5:1 triacylglycerol-to-cholesterol ratio in VLDL. These are estimates,
with no assertion of equality to measured LDL or VLDL cholesterol.

Sources: E. E. Abali, S. D. Cline, D. S. Franklin and S. M. Viselli,
Lippincott Illustrated Reviews: Biochemistry, 9th ed. (2025), Chapter 18, Section VI.A;
W. T. Friedewald, R. I. Levy and D. S. Fredrickson, Clinical Chemistry 18(6) (1972),
499–502, PMID 4337382; S. S. Martin et al., JAMA 310(19) (2013), 2061–2068,
https://doi.org/10.1001/jama.2013.280532. -/
public def_wanted ldlCholesterolEstimate (C H T r : ℝ) (hr : 0 < r) :
    { L : ℝ // L = C - H - T / r }

end WantedExt.Biology.FriedewaldEstimateWanted
