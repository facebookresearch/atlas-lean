/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

open MeasureTheory
open scoped ENNReal

namespace WantedExt.Probability.LogarithmicPotential

/-- The logarithmic potential `Uμ(z) = -∫ log |z - w| dμ(w)`, as an extended integral.
For `ℓ(w) = log |z - w|`, this is `∫ ℓ⁻ - ∫ ℓ⁺`, with `log 0 = -∞`.
This is defined for every measure `μ`: when both `∫ ℓ⁻` and `∫ ℓ⁺` are infinite,
the value is `-∞` (`⊥`) by the `EReal` subtraction convention `⊤ - ⊤ = ⊥`
(`EReal.sub_top`). Under the probability and logarithmic-moment hypotheses of
`logarithmicPotential_locallyIntegrable`, `∫ ℓ⁺` is finite, so this ambiguous case
does not occur and the difference takes values in `(-∞, +∞]`. -/
public noncomputable def logarithmicPotential (μ : Measure ℂ) (z : ℂ) : EReal :=
  let ℓ : ℂ → EReal := fun w => ENNReal.log (ENNReal.ofReal ‖z - w‖)
  ((∫⁻ w, (-ℓ w).toENNReal ∂μ) : EReal) - ((∫⁻ w, (ℓ w).toENNReal ∂μ) : EReal)

/-- **Local integrability of the logarithmic potential.** A probability measure on the
complex plane with finite logarithmic moment `∫ log (1 + |w|) dμ(w) < ∞` has logarithmic potential
`Uμ(z) = -∫ log |z - w| dμ(w)` taking values in `(-∞, +∞]` and locally integrable
with respect to planar Lebesgue measure.

The moment condition is a finite nonnegative extended integral. The positive part of
`log |z - w|` has finite integral for every `z`, making the defining difference well-defined.
The potential is finite Lebesgue-almost everywhere; its real representative is locally
integrable. This finiteness clause retains the extended-valued meaning when using `EReal.toReal`.

Sources: T. Tao, *Topics in Random Matrix Theory*, Graduate Studies in Mathematics 132,
American Mathematical Society (2012), Chapter 2, §2.8, Lemma 2.8.1,
https://doi.org/10.1090/gsm/132; C. Bordenave and D. Chafaï, *Around the circular law*,
Probab. Surv. 9 (2012), 1–89, §4.1, https://doi.org/10.1214/11-PS183. -/
public theorem_wanted logarithmicPotential_locallyIntegrable (μ : Measure ℂ)
    [IsProbabilityMeasure μ]
    (hlog : (∫⁻ w, ENNReal.ofReal (Real.log (1 + ‖w‖)) ∂μ) < ⊤) :
    (∀ z : ℂ, (∫⁻ w, (ENNReal.log (ENNReal.ofReal ‖z - w‖)).toENNReal ∂μ) < ⊤) ∧
    (∀ z : ℂ, logarithmicPotential μ z ≠ ⊥) ∧
    (∀ᵐ z ∂(volume : Measure ℂ), logarithmicPotential μ z ≠ ⊤) ∧
    LocallyIntegrable (fun z => (logarithmicPotential μ z).toReal) (volume : Measure ℂ)

end WantedExt.Probability.LogarithmicPotential
