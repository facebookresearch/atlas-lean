/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Biophysics.Pharmacodynamics

/-!
# Dayneka–Garg–Jusko indirect-response models

The drug factors, the baseline, the labels of the four models and the right-hand sides of the
indirect-response models of Dayneka, Garg and Jusko (1993), for a physiological response whose
production or loss a drug inhibits or stimulates. The factors reuse the repository's
baseline-plus-increment response. `WantedExt.Biology.Biophysics.DaynekaGargJuskoWanted` states
the responses these models define.

Source: N. L. Dayneka, V. Garg and W. J. Jusko, "Comparison of four basic models of indirect
pharmacodynamic responses", J. Pharmacokinet. Biopharm. 21 (1993) 457–478,
doi:10.1007/BF01061691.
-/

@[expose] public section

namespace Domains.Biology.Biophysics.IndirectResponse

/-- **Inhibitory drug factor.**
Hill inhibition factor at drug concentration $C$, for maximal fractional inhibition $I_{\max}$,
potency $IC_{50}$ and Hill exponent $\gamma$:
$I(C) = 1 - I_{\max} C^\gamma / (IC_{50}^\gamma + C^\gamma)$, the baseline-plus-increment response
with baseline $1$ and increment $-I_{\max}$. -/
noncomputable def inhibFactor (Imax IC50 γ C : ℝ) : ℝ :=
  MathlibExt.Biology.Biophysics.Pharmacodynamics.response 1 (-Imax) IC50 γ C

/-- **Stimulatory drug factor.**
Hill stimulation factor at drug concentration $C$, for maximal fractional stimulation $S_{\max}$,
potency $SC_{50}$ and Hill exponent $\gamma$:
$S(C) = 1 + S_{\max} C^\gamma / (SC_{50}^\gamma + C^\gamma)$, the baseline-plus-increment response
with baseline $1$ and increment $S_{\max}$. -/
noncomputable def stimFactor (Smax SC50 γ C : ℝ) : ℝ :=
  MathlibExt.Biology.Biophysics.Pharmacodynamics.response 1 Smax SC50 γ C

/-- **Baseline response $k_{in}/k_{out}$.**
Pre-drug baseline response $R_0 = k_{in}/k_{out}$ for zero-order production rate $k_{in}$ and
first-order loss rate $k_{out}$. -/
noncomputable def baseline (kin kout : ℝ) : ℝ :=
  kin / kout

/-- **Labels of the four indirect-response models.**
Labels `I`, `II`, `III` and `IV` of the four Dayneka–Garg–Jusko indirect-response
models: inhibition of production, inhibition of loss, stimulation of production and
stimulation of loss (each model's equation is `modelRHS`). -/
inductive Model
  | I | II | III | IV

/-- **Right-hand side of an indirect-response model.**
Right-hand side of the response ODE for model `m` at drug concentration $C_t$ and response $R$, for
zero-order production rate $k_{in}$, first-order loss rate $k_{out}$, maximal fractional inhibition
$I_{\max}$ and stimulation $S_{\max}$, potencies $IC_{50}$ and $SC_{50}$ and Hill exponent $\gamma$,
with $I = \mathrm{inhibFactor}(I_{\max}, IC_{50}, \gamma, C_t)$ and
$S = \mathrm{stimFactor}(S_{\max}, SC_{50}, \gamma, C_t)$: $k_{in} I - k_{out} R$ for Model I
(inhibition of production), $k_{in} - k_{out} I R$ for Model II (inhibition of loss),
$k_{in} S - k_{out} R$ for Model III (stimulation of production) and $k_{in} - k_{out} S R$ for
Model IV (stimulation of loss). -/
noncomputable def modelRHS (m : Model) (kin kout IC50 SC50 γ Imax Smax Ct R : ℝ) : ℝ :=
  match m with
  | .I => kin * inhibFactor Imax IC50 γ Ct - kout * R
  | .II => kin - kout * inhibFactor Imax IC50 γ Ct * R
  | .III => kin * stimFactor Smax SC50 γ Ct - kout * R
  | .IV => kin - kout * stimFactor Smax SC50 γ Ct * R

end Domains.Biology.Biophysics.IndirectResponse
