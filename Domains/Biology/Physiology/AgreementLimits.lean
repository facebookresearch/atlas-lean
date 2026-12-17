/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Estimated limits of agreement for paired devices

The estimated 95% limits of agreement of Bland and Altman are the mean of the paired differences
plus and minus 1.96 sample standard deviations (`agreementLimits`).

Source: J. M. Bland and D. G. Altman, "Statistical methods for assessing agreement between two
methods of clinical measurement", The Lancet (1986), "Measuring agreement",
https://www-users.york.ac.uk/~mb55/meas/ba.pdf.
-/

@[expose] public section

namespace MathlibExt.Biology.Physiology.AgreementLimits

/-- The estimated 95% limits of agreement of two measurement methods, with the 1.96 convention.
For `n ≥ 2` independent subjects with one pair of readings each, let `d i` be the difference
device A minus device B for subject `i`, the vertical coordinate of the difference-versus-mean
plot. With the estimated bias `d̄ = (∑ i, d i) / n` and the sample standard deviation
`s_d = √((∑ i, (d i - d̄)²) / (n - 1))`, the limits are `d̄ - 1.96 s_d` and `d̄ + 1.96 s_d`,
returned as a pair. They estimate population limits when the differences are approximately
normal with approximately constant bias and spread; they do not guarantee that 95% of a sample
falls inside them.

Source: J. M. Bland and D. G. Altman, "Statistical methods for assessing agreement between two
methods of clinical measurement", The Lancet (1986), Table 1, "Measuring agreement" and
"Precision of estimated limits of agreement", https://www-users.york.ac.uk/~mb55/meas/ba.pdf. -/
noncomputable def agreementLimits {n : ℕ} (d : Fin n → ℝ) : ℝ × ℝ :=
  let dbar := (∑ i, d i) / n
  let s := Real.sqrt ((∑ i, (d i - dbar) ^ 2) / (n - 1))
  (dbar - 1.96 * s, dbar + 1.96 * s)

end MathlibExt.Biology.Physiology.AgreementLimits
