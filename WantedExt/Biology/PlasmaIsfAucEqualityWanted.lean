/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

@[expose] public section

namespace WantedExt.Biology.PlasmaIsfAucEqualityWanted

open MeasureTheory Set

/-- Area under the curve on `[0, ∞)`: `AUC C = ∫ t in Ici 0, C t`. -/
noncomputable def AUC (C : ℝ → ℝ) : ℝ :=
  ∫ t in Ici (0 : ℝ), C t

/-- **Equality of plasma and interstitial-fluid AUC under passive exchange.**
Let `Cp : ℝ → ℝ` be the free drug concentration in plasma and `Cisf : ℝ → ℝ` the free
concentration in the interstitial fluid (ISF), for `t ≥ 0`. Assume no local elimination in
tissue, plasma and ISF as the only relevant compartments, and passive exchange with constant
rate `kD > 0`: `Cisf` has right derivative `kD * (Cp t - Cisf t)` within `[0, ∞)` at every
`t ≥ 0`, with `Cisf 0 = 0`. If the plasma exposure `AUC Cp` is finite, then the ISF exposure
is finite and equals it: `IntegrableOn Cisf (Ici 0) ∧ AUC Cisf = AUC Cp`. The value of `kD`
only changes how fast ISF exposure accumulates, not its total.

Source: M. K. Erdal, T. E. Kippin, J. P. Hespanha, K. W. Plaxco, "Methods of estimating plasma
pharmacokinetics from minimally invasive, high temporal resolution measurements of interstitial
fluid drug concentrations", Clin. Transl. Sci. 18 (2025), e70248, Theorem 1 and Eq. (1),
https://doi.org/10.1111/cts.70248 (PMCID: PMC12224287). -/
public theorem_wanted auc_isf_eq_auc_plasma (Cp Cisf : ℝ → ℝ) (kD : ℝ)
    (hkD : 0 < kD)
    (hCp_nonneg : ∀ t, 0 ≤ t → 0 ≤ Cp t)
    (hCp_int : IntegrableOn Cp (Ici (0 : ℝ)))
    (hinit : Cisf 0 = 0)
    (hode : ∀ t, 0 ≤ t → HasDerivWithinAt Cisf (kD * (Cp t - Cisf t)) (Ici (0 : ℝ)) t) :
    IntegrableOn Cisf (Ici (0 : ℝ)) ∧ AUC Cisf = AUC Cp

end WantedExt.Biology.PlasmaIsfAucEqualityWanted
