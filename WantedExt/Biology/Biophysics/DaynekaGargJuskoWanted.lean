/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# The Dayneka–Garg–Jusko indirect-response models

Dayneka, Garg and Jusko (1993) describe four basic models of indirect
pharmacodynamic response for a physiological biomarker `R` whose turnover is
modulated by a drug. With zero-order production rate `kin > 0` and first-order
loss rate `kout > 0`, the pre-drug baseline is `R0 = kin / kout`. The drug
effect enters through Hill modulation factors on the normalized Hill fraction
`C^γ / (K^γ + C^γ)`: inhibition `I(C) = 1 - Imax * C^γ / (IC50^γ + C^γ)` with
`Imax ∈ (0, 1]`, and stimulation `S(C) = 1 + Smax * C^γ / (SC50^γ + C^γ)` with
`Smax > 0`, where `IC50, SC50 > 0` are potency parameters and `γ > 0` is the
Hill exponent. Starting from `R(0) = R0`, the four models for the response
`R(t)` driven by a continuous nonnegative concentration profile `C(t)` are
Model I (inhibition of production), Model II (inhibition of loss), Model III
(stimulation of production) and Model IV (stimulation of loss), as stated in
`IsSolution`. The factors reuse the repository's baseline-plus-increment
response. Recorded here: for each of the four models, the indirect response
starting from the baseline and satisfying its ODE.

Sources: N. L. Dayneka, V. Garg and W. J. Jusko, "Comparison of four basic
models of indirect pharmacodynamic responses", J. Pharmacokinet. Biopharm. 21
(1993) 457–478, doi:10.1007/BF01061691.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Dynamics.GoldbeterKoshland
public import Domains.Biology.Biophysics.Pharmacodynamics
public import Mathlib.Analysis.Calculus.Deriv.Basic

@[expose] public section

namespace WantedExt.Biology.Biophysics.DaynekaGargJuskoWanted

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

/-- **Solutions of an indirect-response model.**
A function $R : \mathbb{R} \to \mathbb{R}$ is a response for model `m` driven by the concentration
profile $C$, with rates $k_{in}, k_{out}$ and drug-effect parameters
$IC_{50}, SC_{50}, \gamma, I_{\max}, S_{\max}$, when $R(0) = k_{in}/k_{out}$ (the baseline $R_0$)
and at every time $t \ge 0$ it has two-sided derivative
$\mathrm{modelRHS}(m, k_{in}, k_{out}, IC_{50}, SC_{50}, \gamma, I_{\max}, S_{\max}, C(t), R(t))$
(so at $t = 0$ it is also differentiable from the left). -/
def IsSolution (m : Model) (C R : ℝ → ℝ)
    (kin kout IC50 SC50 γ Imax Smax : ℝ) : Prop :=
  R 0 = baseline kin kout ∧
    ∀ t, 0 ≤ t →
      HasDerivAt R (modelRHS m kin kout IC50 SC50 γ Imax Smax (C t) (R t)) t

/-- **Dayneka–Garg–Jusko indirect response** (Dayneka–Garg–Jusko 1993): for a
continuous nonnegative concentration profile `C` on `[0, ∞)`, positive turnover
constants `kin, kout > 0`, potency parameters `IC50, SC50 > 0`, Hill exponent
`γ > 0`, maximal fractional inhibition `Imax ∈ (0, 1]` and maximal fractional
stimulation `Smax > 0`, the physiological response `R` for model `m`, starting
from the baseline `R0 = kin / kout` and satisfying the model ODE at every
`t ≥ 0` (two-sided derivatives, as for the repository's excitable-membrane model;
`R` and `C` are global functions, constrained only on `[0, ∞)`).

Source: Dayneka, Garg and Jusko (1993), indirect-response Models I–IV,
doi:10.1007/BF01061691. -/
public def_wanted indirectResponse (m : Model) (C : ℝ → ℝ)
    (kin kout IC50 SC50 γ Imax Smax : ℝ)
    (hC : ContinuousOn C (Set.Ici 0))
    (hCnn : ∀ t, 0 ≤ t → 0 ≤ C t)
    (hkin : 0 < kin) (hkout : 0 < kout)
    (hIC : 0 < IC50) (hSC : 0 < SC50) (hγ : 0 < γ)
    (hImax0 : 0 < Imax) (hImax1 : Imax ≤ 1) (hSmax : 0 < Smax) :
    { R : ℝ → ℝ // IsSolution m C R kin kout IC50 SC50 γ Imax Smax }

end WantedExt.Biology.Biophysics.DaynekaGargJuskoWanted
