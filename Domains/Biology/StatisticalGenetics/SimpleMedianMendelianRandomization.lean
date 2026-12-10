/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.StatisticalGenetics.MendelianRandomization
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Algebra.Ring.Parity

/-!
# The simple median Mendelian randomization estimator

The simple median of finitely many reals (`simpleMedian`) and the simple median of the single-SNP
ratio estimates (`simpleMedianMREstimator`) of Bowden, Davey Smith, Haycock and Burgess (2016).
These keep the names they had in
`WantedExt.Biology.StatisticalGenetics.SimpleMedianMendelianRandomizationWanted`, which states
their consistency and re-exports this module.
-/

@[expose] public section

namespace WantedExt.Biology.StatisticalGenetics.SimpleMedianMendelianRandomizationWanted

open MathlibExt.Biology.StatisticalGenetics.MendelianRandomization (ratioEstimate)

/-- The simple median of reals `x_1, …, x_J` with order statistics `x_(1) ≤ ⋯ ≤ x_(J)`:
`x_(k+1)` when `J = 2k + 1` is odd, `(x_(k) + x_(k+1)) / 2` when `J = 2k ≥ 2` is even, and `0` when
`J = 0`, by convention. -/
noncomputable def simpleMedian {J : ℕ} (x : Fin J → ℝ) : ℝ :=
  if _hJ : J = 0 then 0
  else if _hodd : Odd J then x (Tuple.sort x ⟨J / 2, by omega⟩)
  else (x (Tuple.sort x ⟨J / 2 - 1, by omega⟩) + x (Tuple.sort x ⟨J / 2, by omega⟩)) / 2

/-- The simple median Mendelian randomization estimator: for gene–exposure estimates `b_X(j)` and
gene–outcome estimates `b_Y(j)` of `J` variants, the simple median of the single-SNP ratio
estimates `β̂_j = b_Y(j) / b_X(j)`, that is `β̂_(k+1)` when `J = 2k + 1` and
`(β̂_(k) + β̂_(k+1)) / 2` when `J = 2k ≥ 2`. It is `0` when `J = 0`, and a ratio is taken to be `0`
where `b_X(j) = 0`. Bowden, Davey Smith, Haycock and Burgess (2016) use `J ≥ 1` variants with
nonzero gene–exposure estimates.

Source: J. Bowden, G. Davey Smith, P. C. Haycock, and S. Burgess, Genetic Epidemiology 40 (2016),
304–314. -/
noncomputable def simpleMedianMREstimator {J : ℕ} (bX bY : Fin J → ℝ) : ℝ :=
  simpleMedian (fun j => ratioEstimate bX bY j)

end WantedExt.Biology.StatisticalGenetics.SimpleMedianMendelianRandomizationWanted
