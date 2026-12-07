/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Order.Interval.Set.Basic

/-!
# Well-stirred versus parallel-tube hepatic clearance ordering

For identical positive hepatic blood flow, unbound drug fraction and intrinsic metabolic
clearance, the parallel-tube sinusoidal model always predicts strictly greater hepatic
extraction and clearance than the well-stirred venous-equilibrium model, while both agree in
the low- and high-extraction limits (Pang–Rowland hepatic clearance ordering).

Sources: M. Rowland, L. Z. Benet, and G. G. Graham, "Clearance concepts in
pharmacokinetics", Journal of Pharmacokinetics and Biopharmaceutics 1(2) (1973), 123–136,
https://doi.org/10.1007/BF01059626; K. S. Pang and M. Rowland, "Hepatic clearance of
drugs. I. Theoretical considerations of a 'well-stirred' model and a 'parallel tube'
model", Journal of Pharmacokinetics and Biopharmaceutics 5(6) (1977), 625–653,
https://doi.org/10.1007/BF01059688.
-/

@[expose] public section

namespace WantedExt.Biology.HepaticClearanceOrderingWanted

open Filter Set Topology

/-- The well-stirred venous-equilibrium hepatic extraction ratio at
`x = fu * CLint / QH`: `x / (1 + x)`. -/
noncomputable def extractionWS (x : ℝ) : ℝ :=
  x / (1 + x)

/-- The parallel-tube sinusoidal hepatic extraction ratio at `x = fu * CLint / QH`:
`1 - e^{-x}`. -/
noncomputable def extractionPT (x : ℝ) : ℝ :=
  1 - Real.exp (-x)

/-- The well-stirred hepatic clearance `QH * fu * CLint / (QH + fu * CLint)`. -/
noncomputable def clearanceWS (QH fu CLint : ℝ) : ℝ :=
  QH * fu * CLint / (QH + fu * CLint)

/-- The parallel-tube hepatic clearance `QH * (1 - e^{-fu * CLint / QH})`. -/
noncomputable def clearancePT (QH fu CLint : ℝ) : ℝ :=
  QH * (1 - Real.exp (-(fu * CLint / QH)))

/-- **Pang–Rowland hepatic clearance ordering.** Fix hepatic blood flow `QH > 0`, unbound
blood fraction `fu ∈ (0, 1]` and intrinsic hepatic metabolic clearance `CLint > 0`, and put
`x = fu * CLint / QH > 0`. The well-stirred venous-equilibrium model predicts extraction
`E^WS = x / (1 + x)` and clearance `CL_H^WS = QH * E^WS`, while the parallel-tube sinusoidal
model predicts `E^PT = 1 - e^{-x}` and `CL_H^PT = QH * E^PT`.

1. For every `x > 0`, `0 < CL_H^WS < CL_H^PT < QH`: the parallel-tube model always predicts
   strictly greater extraction and clearance.
2. As `x → 0⁺`, both `CL_H^WS / (fu * CLint) = E^WS(x) / x → 1` and
   `CL_H^PT / (fu * CLint) = E^PT(x) / x → 1` (low-extraction capacity-limited limit).
3. As `x → ∞`, both `CL_H^WS → QH` and `CL_H^PT → QH`, while the surviving-fraction ratio
   `(1 - E^PT) / (1 - E^WS) = (1 + x) * e^{-x} → 0` (high-extraction perfusion-limited
   limit).

Sources: M. Rowland, L. Z. Benet, and G. G. Graham, "Clearance concepts in
pharmacokinetics", Journal of Pharmacokinetics and Biopharmaceutics 1(2) (1973), 123–136,
https://doi.org/10.1007/BF01059626; K. S. Pang and M. Rowland, "Hepatic clearance of
drugs. I. Theoretical considerations of a 'well-stirred' model and a 'parallel tube'
model", Journal of Pharmacokinetics and Biopharmaceutics 5(6) (1977), 625–653,
https://doi.org/10.1007/BF01059688. -/
public theorem_wanted hepatic_clearance_ordering
    {QH fu CLint : ℝ} (hQ : 0 < QH) (hfu : fu ∈ Ioc (0 : ℝ) 1) (hCL : 0 < CLint) :
    clearanceWS QH fu CLint = QH * extractionWS (fu * CLint / QH) ∧
    clearancePT QH fu CLint = QH * extractionPT (fu * CLint / QH) ∧
    (∀ y : ℝ, 0 < y →
      0 < QH * extractionWS y ∧
      QH * extractionWS y < QH * extractionPT y ∧
      QH * extractionPT y < QH) ∧
    Tendsto (fun y : ℝ => extractionWS y / y) (nhdsWithin (0 : ℝ) (Ioi 0)) (𝓝 1) ∧
    Tendsto (fun y : ℝ => extractionPT y / y) (nhdsWithin (0 : ℝ) (Ioi 0)) (𝓝 1) ∧
    Tendsto (fun y : ℝ => QH * extractionWS y) atTop (𝓝 QH) ∧
    Tendsto (fun y : ℝ => QH * extractionPT y) atTop (𝓝 QH) ∧
    (∀ y : ℝ, 0 < y →
      (1 - extractionPT y) / (1 - extractionWS y) = (1 + y) * Real.exp (-y)) ∧
    Tendsto (fun y : ℝ => (1 - extractionPT y) / (1 - extractionWS y)) atTop (𝓝 0)

end WantedExt.Biology.HepaticClearanceOrderingWanted
