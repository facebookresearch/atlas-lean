/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Proportional rescaling to the all-cause envelope

The cause of death correction (CoDCorrect) of the Global Burden of Disease Study: GBD 2016 Causes
of Death Collaborators, *Global, regional, and national age-sex specific mortality for 264 causes
of death, 1980–2016: a systematic analysis for the Global Burden of Disease Study 2016*, The Lancet
390 (2017), 1151–1210 (doi:10.1016/S0140-6736(17)32152-9), Methods, “CoDCorrect algorithm for
combining estimates”, and appendix 1, section 4.3.2.

## Model

Fix a stratum (a location, a year, an age group and a sex) and a finite type `ι` of mutually
exclusive, collectively exhaustive causes of death. A posterior draw of the cause-specific models
is a vector `d : ι → ℝ`, where `d c` is the number of deaths from cause `c` in that draw, and the
matching draw of all-cause deaths, the envelope, is `E : ℝ`. The proportionally corrected draw
multiplies every cause by the same factor `E / ∑ c', d c'`:

`rescaleToEnvelope d E c = d c * (E / ∑ c', d c')`.

The source corrects its 1000 draws one by one, pairing each draw of the cause-specific models with a
draw of the all-cause model. The definition and the results below are stated for one such pair
`(d, E)`, so they hold for every draw. Draws of deaths have `d c ≥ 0` and `E ≥ 0`; none of the
results below needs this, and `rescaleToEnvelope_nonneg` shows that the corrected draws are then
nonnegative too.

## Main results

* `sum_rescaleToEnvelope`: if `0 < ∑ c, d c`, the corrected draws sum to the envelope.
* `rescaleToEnvelope_preserves_fractions`: if `0 < ∑ c, d c`, then for `0 < E` every corrected
  cause fraction `rescaleToEnvelope d E c / E` is the uncorrected `d c / ∑ c', d c'`, for `E = 0`
  every corrected draw is `0`, and for `0 < E` the ratios of the corrected draws of two causes are
  those of the uncorrected ones.
* `eq_rescaleToEnvelope_iff`: if `0 < ∑ c, d c`, the corrected draw is the unique vector
  proportional to `d` that sums to `E`.

The source applies the same rescaling down its hierarchy of causes, with the corrected deaths of a
parent cause in place of the envelope, and, within a smaller group of causes, to correct the
miscoding of deaths from Alzheimer's and Parkinson's disease (appendix 1, section 4.1.2). This file
models one rescaling, not that hierarchy or that correction.
-/

@[expose] public section

set_option autoImplicit false

namespace Domains.Biology.Epidemiology.CauseOfDeathEnvelope

open Finset

variable {ι : Type*} [Fintype ι]

/-- **Proportional rescaling to the all-cause envelope.** In a stratum (a location, a year, an age
group and a sex) with a finite type `ι` of mutually exclusive, collectively exhaustive causes of
death, let `d : ι → ℝ` be a posterior draw of the deaths from each cause produced by cause-specific
models, and `E` the matching draw of all-cause deaths, the envelope. The proportionally corrected
draw multiplies every cause by the same factor `E / ∑ c', d c'`:

`rescaleToEnvelope d E c = d c * (E / ∑ c', d c')`.

Draws of deaths have `d c ≥ 0` and `E ≥ 0`, and the correction is meant for `∑ c, d c > 0`. The
definition reads the formula for every `d` and every `E`, with `x / 0 = 0` when `∑ c, d c = 0`.

GBD 2016 Causes of Death Collaborators, The Lancet 390 (2017), 1151–1210, Methods, “CoDCorrect
algorithm for combining estimates”, and appendix 1, section 4.3.2. -/
noncomputable def rescaleToEnvelope (d : ι → ℝ) (E : ℝ) (c : ι) : ℝ :=
  d c * (E / ∑ c', d c')

variable {d : ι → ℝ} {E : ℝ}

theorem rescaleToEnvelope_eq_smul (d : ι → ℝ) (E : ℝ) :
    rescaleToEnvelope d E = (E / ∑ c, d c) • d := by
  ext c
  exact mul_comm _ _

@[simp]
theorem rescaleToEnvelope_zero_right (d : ι → ℝ) : rescaleToEnvelope d 0 = 0 := by
  ext c
  simp [rescaleToEnvelope]

theorem rescaleToEnvelope_nonneg (hd : ∀ c, 0 ≤ d c) (hE : 0 ≤ E) (c : ι) :
    0 ≤ rescaleToEnvelope d E c :=
  mul_nonneg (hd c) (div_nonneg hE (sum_nonneg fun c _ => hd c))

theorem rescaleToEnvelope_div_envelope (hE : E ≠ 0) (c : ι) :
    rescaleToEnvelope d E c / E = d c / ∑ c', d c' := by
  rw [rescaleToEnvelope, ← mul_div_assoc, div_right_comm, mul_div_cancel_right₀ _ hE]

theorem rescaleToEnvelope_div_rescaleToEnvelope (hd : ∑ c, d c ≠ 0) (hE : E ≠ 0) (c c' : ι) :
    rescaleToEnvelope d E c / rescaleToEnvelope d E c' = d c / d c' :=
  mul_div_mul_right (d c) (d c') (div_ne_zero hE hd)

/-- **The proportionally corrected draws sum to the envelope.** In a stratum with a finite type `ι`
of causes of death, let `d : ι → ℝ` be a posterior draw of the deaths from each cause produced by
cause-specific models, with `∑ c, d c > 0`, and `E` the matching draw of all-cause deaths. Then the
proportionally corrected draws `rescaleToEnvelope d E c = d c * (E / ∑ c', d c')` sum to the
envelope: `∑ c, rescaleToEnvelope d E c = E`.

The correction is that of GBD 2016 Causes of Death Collaborators, The Lancet 390 (2017), 1151–1210,
Methods, “CoDCorrect algorithm for combining estimates”, and appendix 1, section 4.3.2. -/
theorem sum_rescaleToEnvelope (hd : 0 < ∑ c, d c) (E : ℝ) :
    ∑ c, rescaleToEnvelope d E c = E := by
  simp only [rescaleToEnvelope, ← sum_mul]
  exact mul_div_cancel₀ E hd.ne'

/-- **Proportional rescaling to the envelope preserves cause fractions.** In a stratum with a
finite type `ι` of causes of death, let `d : ι → ℝ` be a posterior draw of the deaths from each
cause produced by cause-specific models, with `∑ c, d c > 0`, and `E` the matching draw of
all-cause deaths, with proportionally corrected draws
`rescaleToEnvelope d E c = d c * (E / ∑ c', d c')`. Then:

* if `E > 0`, the corrected cause fractions are the uncorrected ones:
  `rescaleToEnvelope d E c / E = d c / ∑ c', d c'` for every cause `c`;
* if `E = 0`, every corrected draw is `0`;
* if `E > 0`, the ratios between causes are preserved:
  `rescaleToEnvelope d E c / rescaleToEnvelope d E c' = d c / d c'` for all causes `c` and `c'`;
  when `d c' = 0`, both sides are `0`, with `x / 0 = 0`.

The correction is that of GBD 2016 Causes of Death Collaborators, The Lancet 390 (2017), 1151–1210,
Methods, “CoDCorrect algorithm for combining estimates”, and appendix 1, section 4.3.2. -/
theorem rescaleToEnvelope_preserves_fractions (hd : 0 < ∑ c, d c) :
    (0 < E → ∀ c, rescaleToEnvelope d E c / E = d c / ∑ c', d c') ∧
      (E = 0 → ∀ c, rescaleToEnvelope d E c = 0) ∧
      (0 < E → ∀ c c', rescaleToEnvelope d E c / rescaleToEnvelope d E c' = d c / d c') := by
  refine ⟨fun hE => rescaleToEnvelope_div_envelope hE.ne', fun hE c => ?_,
    fun hE => rescaleToEnvelope_div_rescaleToEnvelope hd.ne' hE.ne'⟩
  rw [hE, rescaleToEnvelope_zero_right, Pi.zero_apply]

/-- **The proportionally corrected draw is the unique proportional vector with the envelope's
total.** In a stratum with a finite type `ι` of causes of death, let `d : ι → ℝ` be a posterior
draw of the deaths from each cause produced by cause-specific models, with `∑ c, d c > 0`, and `E`
the matching draw of all-cause deaths. A vector `v : ι → ℝ` is the proportionally corrected draw,
`v c = rescaleToEnvelope d E c = d c * (E / ∑ c', d c')` for every cause `c`, if and only if `v` is
proportional to `d`, `v c = k * d c` for every cause `c` for some real `k`, and sums to the
envelope, `∑ c, v c = E`. So the corrected draw is the unique vector proportional to `d` that sums
to `E`.

The correction is that of GBD 2016 Causes of Death Collaborators, The Lancet 390 (2017), 1151–1210,
Methods, “CoDCorrect algorithm for combining estimates”, and appendix 1, section 4.3.2. -/
theorem eq_rescaleToEnvelope_iff (hd : 0 < ∑ c, d c) {v : ι → ℝ} :
    v = rescaleToEnvelope d E ↔ (∃ k : ℝ, v = k • d) ∧ ∑ c, v c = E := by
  constructor
  · rintro rfl
    exact ⟨⟨_, rescaleToEnvelope_eq_smul d E⟩, sum_rescaleToEnvelope hd E⟩
  · rintro ⟨⟨k, rfl⟩, hsum⟩
    rw [rescaleToEnvelope_eq_smul, ← hsum]
    congr 1
    simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum]
    exact (mul_div_cancel_right₀ k hd.ne').symm

end Domains.Biology.Epidemiology.CauseOfDeathEnvelope
