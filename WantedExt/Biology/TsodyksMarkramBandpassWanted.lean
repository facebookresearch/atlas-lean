/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Topology.Order.Basic

/-
# Band-pass frequency tuning of a facilitating–depressing synapse

In the continuous mean-field steady-state approximation of a Tsodyks–Markram synapse
with both facilitation and depression, per-spike synaptic efficacy as a function of
the driving rate `f` has a unique interior band-pass peak if and only if facilitation
dominates depression at low rates. Above the threshold the efficacy is strictly
unimodal with an explicit peak rate; at or below it the efficacy has negative
derivative at every positive rate, i.e. the synapse is a low-pass filter.
-/

@[expose] public section

namespace WantedExt.Biology.TsodyksMarkramBandpassWanted

open Real

noncomputable def uMf (U τF f : ℝ) : ℝ :=
  U * (1 + f * τF) / (1 + U * f * τF)

noncomputable def xMf (U τF τD f : ℝ) : ℝ :=
  1 / (1 + uMf U τF f * f * τD)

noncomputable def efficacyMf (A U τF τD f : ℝ) : ℝ :=
  A * uMf U τF f * xMf U τF τD f

noncomputable def fPeak (U τF τD : ℝ) : ℝ :=
  (1 / τF) * (√(τF * (1 - U) / (U * τD)) - 1)

/-- **Band-pass frequency tuning of a facilitating–depressing synapse.** In the
continuous mean-field steady-state approximation of a Tsodyks–Markram synapse with
baseline utilization `0 < U < 1`, facilitation time `τF > 0`, depression time `τD > 0`
and absolute efficacy `A > 0` driven at rate `f ≥ 0`, the steady-state release
probability is `uMf U τF f = U * (1 + f * τF) / (1 + U * f * τF)`, the available
resources are `xMf U τF τD f = 1 / (1 + uMf U τF f * f * τD)`, and the per-spike
efficacy `efficacyMf A U τF τD f = A * uMf U τF f * xMf U τF τD f` equals the closed
form `A * U * (1 + f * τF) / (1 + U * f * (τF + τD) + U * f ^ 2 * τF * τD)`. If
`τF * (1 - U) > U * τD` (facilitation dominates depression at low rates) the efficacy
is strictly unimodal on `(0, ∞)`: strictly increasing on `(0, fPeak U τF τD)` and
strictly decreasing on `(fPeak U τF τD, ∞)`, attaining its unique maximum at the
positive root `fPeak U τF τD = (1 / τF) * (√(τF * (1 - U) / (U * τD)) - 1)`. If
`τF * (1 - U) ≤ U * τD` the derivative of the efficacy is negative at every `f > 0`,
so the synapse acts as a low-pass filter on `(0, ∞)`. Hence a unique interior
band-pass peak exists if and only if `τF * (1 - U) > U * τD`.

Sources: M. Tsodyks, K. Pawelzik and H. Markram, "Neural networks with dynamic
synapses", Neural Computation 10(4) (1998), 821–835, §2,
https://doi.org/10.1162/089976698300017502; P. Dayan and L. F. Abbott, Theoretical
Neuroscience, MIT Press, 2001, Ch. 5, §5.8,
https://mitpress.mit.edu/9780262541855/theoretical-neuroscience/. -/
public theorem_wanted meanField_efficacy_bandpass
    (U τF τD A : ℝ) (hU0 : 0 < U) (hU1 : U < 1)
    (hτF : 0 < τF) (hτD : 0 < τD) (hA : 0 < A) :
    (∀ f : ℝ, 0 ≤ f →
      efficacyMf A U τF τD f
        = A * U * (1 + f * τF) / (1 + U * f * (τF + τD) + U * f ^ 2 * τF * τD))
    ∧ (τF * (1 - U) > U * τD →
        0 < fPeak U τF τD
        ∧ StrictMonoOn (efficacyMf A U τF τD) (Set.Ioo 0 (fPeak U τF τD))
        ∧ StrictAntiOn (efficacyMf A U τF τD) (Set.Ioi (fPeak U τF τD))
        ∧ ∀ f : ℝ, 0 < f → f ≠ fPeak U τF τD →
            efficacyMf A U τF τD f < efficacyMf A U τF τD (fPeak U τF τD))
    ∧ (τF * (1 - U) ≤ U * τD →
        ∀ f : ℝ, 0 < f → deriv (efficacyMf A U τF τD) f < 0)
    ∧ ((∃ fstar : ℝ, 0 < fstar
          ∧ StrictMonoOn (efficacyMf A U τF τD) (Set.Ioo 0 fstar)
          ∧ StrictAntiOn (efficacyMf A U τF τD) (Set.Ioi fstar)
          ∧ ∀ f : ℝ, 0 < f → f ≠ fstar →
              efficacyMf A U τF τD f < efficacyMf A U τF τD fstar)
        ↔ τF * (1 - U) > U * τD)

end WantedExt.Biology.TsodyksMarkramBandpassWanted
