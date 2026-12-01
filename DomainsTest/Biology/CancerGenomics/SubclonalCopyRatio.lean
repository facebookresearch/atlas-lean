/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.SubclonalCopyRatio
import Mathlib.Tactic.NormNum

/-! Tests for the mixture copy ratio of a subclonal copy-number event: concrete mixture copy
numbers and log copy ratios, the clonal and diploid endpoints, the coincidence of a subclonal
event with a clonal event at a lower tumour fraction, why strict monotonicity needs `c ≠ 2` and
`n < 1`, the junk value `Real.log 0 = 0`, and a non-diploid tumour in which a smaller cellular
prevalence and a lower tumour fraction move the log copy ratio in opposite directions while both
move the mixture copy number toward `2`. -/

namespace DomainsTest.Biology.CancerGenomics.SubclonalCopyRatio

open MathlibExt.Biology.CancerGenomics.Absolute Domains.Biology.CancerGenomics.SubclonalCopyRatio
open Domains.Biology.CancerGenomics.SubclonalCopyRatio.logCopyRatio

/-! ### Concrete values (`n = 1/2`) -/

/-- A gain (`c = 3`) carried by half the tumour cells: `1 + 1/2 + 3/4 = 9/4`. -/
example : subclonalMixCopy (1 / 2) 3 (1 / 2) = 9 / 4 := by norm_num [subclonalMixCopy]

/-- The same value as a clonal gain at tumour fraction `(1 - 1/2)(1 - 1/2) = 1/4`. -/
example : mixCopy (1 / 4) 3 = 9 / 4 := by norm_num [mixCopy]

example : subclonalMixCopy (1 / 2) 3 (1 / 2) = mixCopy ((1 - 1 / 2) * (1 - 1 / 2)) 3 :=
  subclonalMixCopy_eq_mixCopy _ _ _

/-- The clonal endpoint `2n + (1 - n)c = 1 + 3/2` and the diploid endpoint `2`. -/
example : subclonalMixCopy (1 / 2) 3 0 = 5 / 2 := by norm_num [subclonalMixCopy]

example : subclonalMixCopy (1 / 2) 3 0 = mixCopy (1 / 2) 3 := by
  rw [subclonalMixCopy_zero]; norm_num

example : subclonalMixCopy (1 / 2) 3 1 = 2 := subclonalMixCopy_one _ _

/-- The affine form at `s = 1/2`: `(1/2)(5/2) + 1 = 9/4`. -/
example : (1 - 1 / 2 : ℝ) * mixCopy (1 - 1 / 2) 3 + 1 / 2 * 2 = 9 / 4 := by norm_num [mixCopy]

/-- The log copy ratio of a clonal gain in a diploid tumour (`φ = 2`): `log ((5/2) / 2)`. -/
example : logCopyRatio (1 / 2) 2 3 0 = Real.log (5 / 4) := by
  norm_num [logCopyRatio, subclonalMixCopy, mixCopy]

/-- A copy-neutral bin of a diploid tumour has log copy ratio `0` at every subclonal fraction. -/
example (s : ℝ) : logCopyRatio (1 / 2) 2 2 s = 0 := by
  norm_num [logCopyRatio, subclonalMixCopy, mixCopy]
  ring_nf
  simp

/-! ### Direction of the monotonicity -/

/-- A loss (`c = 1`) rises toward `2`, a gain (`c = 3`) falls toward `2`. -/
example : StrictMono (subclonalMixCopy (1 / 2) 1) :=
  strictMono_subclonalMixCopy (by norm_num) (by norm_num)

example : StrictAnti (subclonalMixCopy (1 / 2) 3) :=
  strictAnti_subclonalMixCopy (by norm_num) (by norm_num)

example : subclonalMixCopy (1 / 2) 1 0 < subclonalMixCopy (1 / 2) 1 1 := by
  norm_num [subclonalMixCopy]

example : subclonalMixCopy (1 / 2) 3 1 < subclonalMixCopy (1 / 2) 3 0 := by
  norm_num [subclonalMixCopy]

/-! ### Strict monotonicity needs `c ≠ 2` and `n < 1` -/

/-- At `c = 2` the mixture copy number is `2` for every `n` and `s`. -/
example (n s : ℝ) : subclonalMixCopy n 2 s = 2 := by
  unfold subclonalMixCopy
  push_cast
  ring

example (n : ℝ) : ¬ StrictMono (subclonalMixCopy n 2) := fun h => by
  have := h (show (0 : ℝ) < 1 by norm_num)
  simp only [subclonalMixCopy_one] at this
  norm_num [subclonalMixCopy] at this
  linarith

/-- At `n = 1` (no tumour DNA) it is `2` for every `c` and `s`. -/
example (c : ℕ) (s : ℝ) : subclonalMixCopy 1 c s = 2 := by
  unfold subclonalMixCopy
  ring

example : ¬ StrictMono (subclonalMixCopy 1 1) := fun h => by
  have := h (show (0 : ℝ) < 1 by norm_num)
  norm_num [subclonalMixCopy] at this

/-! ### The junk value `Real.log 0 = 0` -/

/-- A homozygous deletion carried by every cell of a pure tumour sample has mixture copy number
`0`, so its log copy ratio is the junk value `0`. -/
example (φ : ℝ) : logCopyRatio 0 φ 0 0 = 0 := by
  simp [logCopyRatio, subclonalMixCopy]

example : ¬ 0 < subclonalMixCopy 0 0 0 := by
  simp [subclonalMixCopy]

/-- So the log copy ratio of a loss is not increasing on `[0, 1]` when `n = 0` and `c = 0`: the
junk value `0` at `s = 0` exceeds `log ((1/2) / 2)` at `s = 1/4`. This is why
`strictMonoOn_logCopyRatio` assumes `0 < n ∨ 0 < c`. -/
example : ¬ StrictMonoOn (logCopyRatio 0 2 0) (Set.Icc 0 1) := by
  intro h
  have h' := h (a := 0) (b := 1 / 4) ⟨le_rfl, zero_le_one⟩ ⟨by norm_num, by norm_num⟩
    (by norm_num)
  have e0 : logCopyRatio 0 2 0 0 = 0 := by simp [logCopyRatio, subclonalMixCopy]
  have e1 : logCopyRatio 0 2 0 (1 / 4) = Real.log (1 / 4) := by
    norm_num [logCopyRatio, subclonalMixCopy, mixCopy]
  rw [e0, e1] at h'
  have : Real.log (1 / 4) < 0 := Real.log_neg (by norm_num) (by norm_num)
  linarith

/-! ### A tetraploid tumour (`φ = 4`) with a three-copy segment (`c = 3`)

From a pure clonal sample (`n = s = 0`), where `μ_3 = log (3/4)`, a smaller cellular prevalence
(`s = 1/2`) and a lower tumour fraction (`n = 1/2`) both lower the mixture copy number from `3`
to `5/2`, toward `2`, but move the log copy ratio in opposite directions: to `log (5/8)` and to
`log (5/6)`. -/

example : subclonalMixCopy 0 3 (1 / 2) = 5 / 2 := by norm_num [subclonalMixCopy]

example : subclonalMixCopy (1 / 2) 3 0 = 5 / 2 := by norm_num [subclonalMixCopy]

example : subclonalMixCopy 0 3 0 = 3 := by norm_num [subclonalMixCopy]

example : logCopyRatio 0 4 3 (1 / 2) < logCopyRatio 0 4 3 0 := by
  have e1 : logCopyRatio 0 4 3 (1 / 2) = Real.log (5 / 8) := by
    norm_num [logCopyRatio, subclonalMixCopy, mixCopy]
  have e0 : logCopyRatio 0 4 3 0 = Real.log (3 / 4) := by
    norm_num [logCopyRatio, subclonalMixCopy, mixCopy]
  rw [e1, e0]
  exact Real.log_lt_log (by norm_num) (by norm_num)

example : logCopyRatio 0 4 3 0 < logCopyRatio (1 / 2) 4 3 0 := by
  have e0 : logCopyRatio 0 4 3 0 = Real.log (3 / 4) := by
    norm_num [logCopyRatio, subclonalMixCopy, mixCopy]
  have e1 : logCopyRatio (1 / 2) 4 3 0 = Real.log (5 / 6) := by
    norm_num [logCopyRatio, subclonalMixCopy, mixCopy]
  rw [e0, e1]
  exact Real.log_lt_log (by norm_num) (by norm_num)

/-- The decrease in `s` is the general one (`strictAntiOn_logCopyRatio`). -/
example : StrictAntiOn (logCopyRatio 0 4 3) (Set.Icc 0 1) :=
  strictAntiOn_logCopyRatio le_rfl (by norm_num) (by norm_num) (by norm_num)

/-- For a loss with `0 < n`, the log copy ratio increases with `s` (`strictMonoOn_logCopyRatio`). -/
example : StrictMonoOn (logCopyRatio (1 / 2) 4 1) (Set.Icc 0 1) :=
  strictMonoOn_logCopyRatio (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (Or.inl (by norm_num))

/-- The clonal scenario of `subclonalMixCopy_eq_mixCopy` is a valid sample: `(1 - n)(1 - s)` is a
tumour fraction in `[0, 1]`. -/
example : (1 - 1 / 2 : ℝ) * (1 - 1 / 3) ∈ Set.Icc (0 : ℝ) 1 :=
  one_sub_mul_one_sub_mem_Icc ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩

end DomainsTest.Biology.CancerGenomics.SubclonalCopyRatio
