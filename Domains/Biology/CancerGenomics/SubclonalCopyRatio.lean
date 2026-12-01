/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.Absolute
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Interval.Set.Instances
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Mixture copy ratio of a subclonal copy-number event

ichorCNA (Adalsteinsson et al. 2017, Methods) models the DNA of a sequenced sample as a mixture: a
fraction `n` comes from non-tumour cells, all diploid, and `1 - n` from tumour cells. A clonal
event of copy number `c`, carried by every tumour cell, has mixture copy number `2n + (1 - n)c`
(Eq. 1), which is `mixCopy (1 - n) c` of the ABSOLUTE algebra. If a fraction `s` of the tumour
cells do not carry the event and keep two copies, the mixture has three components and the
mixture copy number is `μ^sub(c, s) = 2n + 2s(1 - n) + (1 - s)(1 - n)c` (Eq. 2,
`logCopyRatio.subclonalMixCopy`); `1 - s` is the event's cellular prevalence. Normalizing by the
sample's average copy number `2n + (1 - n)φ = mixCopy (1 - n) φ`, with `φ` the average tumour
ploidy, gives the expected log copy ratio of a bin in copy-number state `c`, the emission mean of
the ichorCNA hidden Markov model, `μ_c = log (μ^sub(c, s) / (2n + (1 - n)φ))` (`logCopyRatio`).

The definitions are total functions of real `n`, `s`, `φ` and a natural-number copy number `c`.
The biological domain is `0 ≤ n ≤ 1`, `0 ≤ s ≤ 1` and `0 < φ`; each result states the hypotheses it
uses.

## Main results

* `logCopyRatio.subclonalMixCopy_eq`: `μ^sub(c, s) = (1 - s)(2n + (1 - n)c) + 2s`, affine in `s`,
  from the clonal value at `s = 0` to the diploid value `2` at `s = 1`.
* `logCopyRatio.strictMono_subclonalMixCopy`, `logCopyRatio.strictAnti_subclonalMixCopy`: for
  `n < 1`, `s ↦ μ^sub(c, s)` is strictly increasing when `c < 2` and strictly decreasing when
  `2 < c`.
* `logCopyRatio.subclonalMixCopy_eq_mixCopy`: an event of cellular prevalence `1 - s` in a sample
  of tumour fraction `1 - n` and a clonal event in a sample of tumour fraction `(1 - n)(1 - s)` have
  the same mixture copy number, `μ^sub(c, s) = mixCopy ((1 - n)(1 - s)) c`.

Also proved: the tumour fraction `(1 - n)(1 - s)` is in `[0, 1]` when `n` and `s` are
(`logCopyRatio.one_sub_mul_one_sub_mem_Icc`); the mixture copy number moves toward `2` as the
non-tumour fraction grows, in the same direction as for the subclonal fraction
(`logCopyRatio.strictMono_subclonalMixCopy_nonTumour`,
`logCopyRatio.strictAnti_subclonalMixCopy_nonTumour`); on the biological domain it is positive
except at `n = s = c = 0` (`logCopyRatio.subclonalMixCopy_pos_iff`); and for fixed `n` and `φ` the
log copy ratio moves with the subclonal fraction in the same direction as the mixture copy number
(`strictMonoOn_logCopyRatio`, `strictAntiOn_logCopyRatio`).

The identities and the monotonicity are derived here from Eqs. 1 and 2; Adalsteinsson et al.
state the mixture means, the emission mean and the clonal/subclonal identifiability problem.

## References

* V. A. Adalsteinsson, G. Ha, S. S. Freeman et al., *Scalable whole-exome sequencing of cell-free
  DNA reveals high concordance with metastatic tumors*, Nat. Commun. 8 (2017), 1324, Methods,
  "ichorCNA: copy number prediction and tumor fraction estimation" (Eqs. 1 and 2 and the
  emission mean).
-/

@[expose] public section

namespace Domains.Biology.CancerGenomics.SubclonalCopyRatio

open MathlibExt.Biology.CancerGenomics.Absolute

/-- **Mixture copy ratio of a subclonal copy-number event** (Adalsteinsson et al. 2017, Methods,
the ichorCNA emission mean). A sample's DNA comes from diploid non-tumour cells in fraction `n` and
from tumour cells in fraction `1 - n`, and a fraction `s` of the tumour cells do not carry an
event of copy number `c` and keep two copies, so that `1 - s` is the event's cellular prevalence.
The expected log copy ratio of a bin in copy-number state `c` is
`μ_c = log (μ^sub(c, s) / (2n + (1 - n)φ))`: the mixture copy number
`μ^sub(c, s) = 2n + 2s(1 - n) + (1 - s)(1 - n)c` (`subclonalMixCopy`, Eq. 2) over the sample's
average copy number `2n + (1 - n)φ = mixCopy (1 - n) φ`, where `φ` is the average tumour ploidy,
and `log` is the natural logarithm `Real.log`. At `s = 0` the numerator is the clonal mixture copy
number `2n + (1 - n)c = mixCopy (1 - n) c` of Eq. 1.

The function is total in real `n`, `φ` and `s` and natural `c`. For `0 ≤ n ≤ 1`, `0 ≤ s ≤ 1` and
`0 < φ` the denominator is positive (`mixCopy_pos`) and the numerator is positive unless
`n = s = 0` and `c = 0` (`subclonalMixCopy_pos_iff`), where the value is the junk value
`Real.log 0 = 0`. -/
noncomputable def logCopyRatio (n φ : ℝ) (c : ℕ) (s : ℝ) : ℝ :=
  Real.log (subclonalMixCopy n c s / mixCopy (1 - n) φ)
where
  /-- The mixture copy number `μ^sub(c, s) = 2n + 2s(1 - n) + (1 - s)(1 - n)c` of a copy-number
  event of copy number `c` that a fraction `s` of the tumour cells do not carry, in a sample whose
  DNA is a fraction `n` from diploid non-tumour cells (Adalsteinsson et al. 2017, Eq. 2):
  non-tumour cells, tumour cells without the event and tumour cells with it contribute `2`, `2`
  and `c` copies, in proportions `n`, `s(1 - n)` and `(1 - s)(1 - n)`. -/
  subclonalMixCopy (n : ℝ) (c : ℕ) (s : ℝ) : ℝ := 2 * n + 2 * s * (1 - n) + (1 - s) * (1 - n) * c

namespace logCopyRatio

variable {n s : ℝ} {c : ℕ}

/-! ### The mixture copy number as a function of the subclonal fraction -/

/-- **The subclonal mixture copy number is affine in the subclonal fraction**, from the clonal
value to the diploid value (derived from Adalsteinsson et al. 2017, Eqs. 1 and 2):
`μ^sub(c, s) = (1 - s)(2n + (1 - n)c) + 2s`, where `2n + (1 - n)c = mixCopy (1 - n) c` is the
mixture copy number of the clonal event. So `μ^sub(c, 0)` is the clonal value and
`μ^sub(c, 1) = 2` (`subclonalMixCopy_zero`, `subclonalMixCopy_one`). This holds for all real `n`
and `s`. -/
theorem subclonalMixCopy_eq (n : ℝ) (c : ℕ) (s : ℝ) :
    subclonalMixCopy n c s = (1 - s) * mixCopy (1 - n) c + s * 2 := by
  unfold subclonalMixCopy mixCopy
  ring

@[simp]
theorem subclonalMixCopy_zero (n : ℝ) (c : ℕ) : subclonalMixCopy n c 0 = mixCopy (1 - n) c := by
  simp [subclonalMixCopy_eq]

@[simp]
theorem subclonalMixCopy_one (n : ℝ) (c : ℕ) : subclonalMixCopy n c 1 = 2 := by
  simp [subclonalMixCopy_eq]

theorem subclonalMixCopy_sub_two (n : ℝ) (c : ℕ) (s : ℝ) :
    subclonalMixCopy n c s - 2 = (1 - n) * (1 - s) * (c - 2) := by
  unfold subclonalMixCopy
  ring

/-- For a copy number `c < 2` (a loss) and a non-tumour fraction `n < 1`, the subclonal mixture
copy number `s ↦ μ^sub(c, s)` is strictly increasing on all of `ℝ` (derived from Adalsteinsson et
al. 2017, Eq. 2). On `[0, 1]` it rises from the clonal value `2n + (1 - n)c` at `s = 0` to `2` at
`s = 1`. -/
theorem strictMono_subclonalMixCopy (hn : n < 1) (hc : c < 2) :
    StrictMono (subclonalMixCopy n c) := by
  intro a b hab
  have hc' : (c : ℝ) < 2 := by exact_mod_cast hc
  have key : subclonalMixCopy n c b - subclonalMixCopy n c a = (1 - n) * (b - a) * (2 - c) := by
    unfold subclonalMixCopy
    ring
  have := mul_pos (mul_pos (sub_pos.2 hn) (sub_pos.2 hab)) (sub_pos.2 hc')
  linarith

/-- For a copy number `2 < c` (a gain) and a non-tumour fraction `n < 1`, the subclonal mixture
copy number `s ↦ μ^sub(c, s)` is strictly decreasing on all of `ℝ` (derived from Adalsteinsson et
al. 2017, Eq. 2). On `[0, 1]` it falls from the clonal value `2n + (1 - n)c` at `s = 0` to `2` at
`s = 1`. -/
theorem strictAnti_subclonalMixCopy (hn : n < 1) (hc : 2 < c) :
    StrictAnti (subclonalMixCopy n c) := by
  intro a b hab
  have hc' : (2 : ℝ) < c := by exact_mod_cast hc
  have key : subclonalMixCopy n c a - subclonalMixCopy n c b = (1 - n) * (b - a) * (c - 2) := by
    unfold subclonalMixCopy
    ring
  have := mul_pos (mul_pos (sub_pos.2 hn) (sub_pos.2 hab)) (sub_pos.2 hc')
  linarith

/-! ### Subclonality and tumour fraction -/

/-- **A subclonal event has the mixture copy number of a clonal event at tumour fraction
`(1 - n)(1 - s)`** (derived from Adalsteinsson et al. 2017, Eqs. 1 and 2). An event of copy
number `c` carried by a fraction `1 - s` of the tumour cells, in a sample of tumour fraction
`1 - n`, and a clonal event of copy number `c` in a sample of tumour fraction `(1 - n)(1 - s)` have
the same mixture copy number: `μ^sub(c, s) = mixCopy ((1 - n)(1 - s)) c`. So the mixture copy
number of a single copy-number state does not separate the two. This holds for all real `n` and
`s`. -/
theorem subclonalMixCopy_eq_mixCopy (n : ℝ) (c : ℕ) (s : ℝ) :
    subclonalMixCopy n c s = mixCopy ((1 - n) * (1 - s)) c := by
  unfold subclonalMixCopy mixCopy
  ring

theorem one_sub_mul_one_sub_mem_Icc (hn : n ∈ Set.Icc (0 : ℝ) 1) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    (1 - n) * (1 - s) ∈ Set.Icc (0 : ℝ) 1 := by
  rw [Set.Icc.mem_iff_one_sub_mem] at hn hs
  exact ⟨mul_nonneg hn.1 hs.1, (mul_le_of_le_one_left hs.1 hn.2).trans hs.2⟩

theorem strictMono_subclonalMixCopy_nonTumour (hs : s < 1) (hc : c < 2) :
    StrictMono fun n => subclonalMixCopy n c s := by
  intro a b hab
  have hc' : (c : ℝ) < 2 := by exact_mod_cast hc
  have key : subclonalMixCopy b c s - subclonalMixCopy a c s = (b - a) * (1 - s) * (2 - c) := by
    unfold subclonalMixCopy
    ring
  have := mul_pos (mul_pos (sub_pos.2 hab) (sub_pos.2 hs)) (sub_pos.2 hc')
  simp only
  linarith

theorem strictAnti_subclonalMixCopy_nonTumour (hs : s < 1) (hc : 2 < c) :
    StrictAnti fun n => subclonalMixCopy n c s := by
  intro a b hab
  have hc' : (2 : ℝ) < c := by exact_mod_cast hc
  have key : subclonalMixCopy a c s - subclonalMixCopy b c s = (b - a) * (1 - s) * (c - 2) := by
    unfold subclonalMixCopy
    ring
  have := mul_pos (mul_pos (sub_pos.2 hab) (sub_pos.2 hs)) (sub_pos.2 hc')
  simp only
  linarith

/-! ### Positivity on the biological domain -/

theorem subclonalMixCopy_nonneg (hn0 : 0 ≤ n) (hn1 : n ≤ 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    0 ≤ subclonalMixCopy n c s := by
  unfold subclonalMixCopy
  have h1 : 0 ≤ 1 - n := by linarith
  have h2 : 0 ≤ 1 - s := by linarith
  have := mul_nonneg (mul_nonneg h2 h1) (Nat.cast_nonneg (α := ℝ) c)
  have := mul_nonneg hs0 h1
  linarith

theorem subclonalMixCopy_pos_iff (hn0 : 0 ≤ n) (hn1 : n ≤ 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    0 < subclonalMixCopy n c s ↔ 0 < n ∨ 0 < s ∨ 0 < c := by
  constructor
  · intro h
    by_contra hne
    simp only [not_or, not_lt, Nat.le_zero] at hne
    obtain ⟨hn, hs, rfl⟩ := hne
    have : n = 0 := le_antisymm hn hn0
    have : s = 0 := le_antisymm hs hs0
    subst n s
    simp [subclonalMixCopy] at h
  · intro h
    have hnn := subclonalMixCopy_nonneg (c := c) hn0 hn1 hs0 hs1
    refine lt_of_le_of_ne hnn fun h0 => ?_
    have h1 : 0 ≤ 1 - n := by linarith
    have h2 : 0 ≤ 1 - s := by linarith
    have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
    have t2 := mul_nonneg hs0 h1
    have t3 := mul_nonneg (mul_nonneg h2 h1) hc0
    unfold subclonalMixCopy at h0
    rcases h with hn | hs | hc
    · linarith
    · rcases h1.lt_or_eq with h1 | h1
      · nlinarith [mul_pos hs h1]
      · linarith
    · have hc' : (0 : ℝ) < c := by exact_mod_cast hc
      rcases h1.lt_or_eq with h1 | h1
      · rcases h2.lt_or_eq with h2 | h2
        · nlinarith [mul_pos (mul_pos h2 h1) hc']
        · nlinarith
      · linarith

end logCopyRatio

/-! ### The log copy ratio -/

open logCopyRatio

variable {n φ : ℝ} {c : ℕ}

theorem logCopyRatio_zero (n φ : ℝ) (c : ℕ) :
    logCopyRatio n φ c 0 = Real.log (mixCopy (1 - n) c / mixCopy (1 - n) φ) := by
  simp [logCopyRatio]

theorem strictMonoOn_logCopyRatio (hn0 : 0 ≤ n) (hn1 : n < 1) (hφ : 0 < φ) (hc : c < 2)
    (h : 0 < n ∨ 0 < c) : StrictMonoOn (logCopyRatio n φ c) (Set.Icc 0 1) := by
  intro a ha b _hb hab
  have hD := mixCopy_pos (α := 1 - n) (by linarith) (by linarith) hφ
  have ha0 : 0 < subclonalMixCopy n c a :=
    (subclonalMixCopy_pos_iff hn0 hn1.le ha.1 ha.2).2 (h.elim Or.inl fun h => Or.inr (Or.inr h))
  unfold logCopyRatio
  exact Real.log_lt_log (div_pos ha0 hD)
    ((div_lt_div_iff_of_pos_right hD).2 (strictMono_subclonalMixCopy hn1 hc hab))

theorem strictAntiOn_logCopyRatio (hn0 : 0 ≤ n) (hn1 : n < 1) (hφ : 0 < φ) (hc : 2 < c) :
    StrictAntiOn (logCopyRatio n φ c) (Set.Icc 0 1) := by
  intro a _ha b hb hab
  have hD := mixCopy_pos (α := 1 - n) (by linarith) (by linarith) hφ
  have hb0 : 0 < subclonalMixCopy n c b :=
    (subclonalMixCopy_pos_iff hn0 hn1.le hb.1 hb.2).2 (Or.inr (Or.inr (by omega)))
  unfold logCopyRatio
  exact Real.log_lt_log (div_pos hb0 hD)
    ((div_lt_div_iff_of_pos_right hD).2 (strictAnti_subclonalMixCopy hn1 hc hab))

end Domains.Biology.CancerGenomics.SubclonalCopyRatio
