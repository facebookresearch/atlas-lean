/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Crypto.Privacy.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Def
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

open MeasureTheory

namespace WantedExt.Biology.BeaconRandomizedResponseWanted

/-- **One-stage biased randomized response.** Report the true bit `x` with probability `p`
and its negation otherwise, as a measure on `Bool`. The weights are totalized through
`ENNReal.ofReal`, so the formula is defined for every real `p`; it is a probability
measure for `0 ≤ p ≤ 1`. -/
noncomputable def biasedResponseOneStage (p : ℝ) (x : Bool) : Measure Bool :=
  ENNReal.ofReal p • Measure.dirac x + ENNReal.ofReal (1 - p) • Measure.dirac (!x)

/-- **Two-stage biased randomized response.** With probability `b` report the true bit `x`;
otherwise run the one-stage device `biasedResponseOneStage b x` again, so the second
trial reports `x` with probability `b` and its negation with probability `1 - b`.
Weights are totalized as in `biasedResponseOneStage`; the device is a probability
measure for `0 ≤ b ≤ 1`. -/
noncomputable def biasedResponseTwoStage (b : ℝ) (x : Bool) : Measure Bool :=
  ENNReal.ofReal b • Measure.dirac x +
    ENNReal.ofReal (1 - b) • biasedResponseOneStage b x

/-- **Biased randomized response for beacon answers.** Each stored presence bit released
through the two-stage device `biasedResponseTwoStage` with bias `b ∈ (0, 1)` is correct
with probability `1 - (1 - b)^2`: "yes" is reported for a true "yes" with probability
`1 - (1 - b)^2` and for a true "no" with probability `(1 - b)^2`, symmetrically for "no".
The mechanism is `ε`-differentially private for one bit with
`ε = |log (1 / (1 - b)^2 - 1)|`, and `ε = log 3` at `b = 1 / 2`. It has the same output
law as the one-stage device at success probability `2 * b - b^2`.

The device is applied once to the stored data rather than independently at each query,
so repeated answers cannot be averaged; in the beacon membership test this perturbation
raises the number of queries needed for a given power.

Sources: M. M. A. Aziz, R. Ghasemi, M. Waliullah and N. Mohammed, "Aftermath of
Bustamante attack on genomic beacon service", BMC Medical Genomics 10 (Suppl. 2)
(2017), Algorithms 1 and 2 and Theorem 1, https://doi.org/10.1186/s12920-017-0278-x. -/
public theorem_wanted biasedRandomizedResponse_privacy_and_law
    (b : ℝ) (hb0 : 0 < b) (hb1 : b < 1) :
    (∀ x : Bool, (biasedResponseTwoStage b x).real {x} = 1 - (1 - b) ^ 2) ∧
    (∀ x : Bool, (biasedResponseTwoStage b x).real {!x} = (1 - b) ^ 2) ∧
    Cslib.Crypto.Privacy.DifferentiallyPrivate Ne (biasedResponseTwoStage b)
      |Real.log (1 / (1 - b) ^ 2 - 1)| 0 ∧
    Cslib.Crypto.Privacy.DifferentiallyPrivate Ne (biasedResponseTwoStage (1 / 2))
      (Real.log 3) 0 ∧
    (∀ x : Bool, biasedResponseTwoStage b x =
      biasedResponseOneStage (2 * b - b ^ 2) x)

end WantedExt.Biology.BeaconRandomizedResponseWanted
