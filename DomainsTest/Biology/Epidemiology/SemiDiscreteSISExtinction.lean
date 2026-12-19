/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Epidemiology.SemiDiscreteSISExtinction

/-!
# Tests for semi-discrete stochastic SIS extinction

Two concrete parameter choices give eventual strictly negative logarithmic growth rates.
The first has strictly dominated noise variance; the second has noise variance equal to
`b + γ` and a deterministic reproduction number above one. Both have positive population,
contact, recovery and noise parameters, positive birth rate, interior initial infection,
and a step size strictly between zero and one.

Source: Y. Kiouvrekis and I. S. Stamatiou, "Domain preserving and strongly converging
explicit scheme for the stochastic SIS epidemic model", Journal of Computational and Applied
Mathematics 456 (2025), 116219, https://doi.org/10.1016/j.cam.2024.116219; preprint
arXiv:2307.14404, Theorem 3 (proved in Section 3), https://doi.org/10.48550/arXiv.2307.14404.
-/

@[expose] public section

namespace DomainsTest.Biology.Epidemiology.SemiDiscreteSISExtinction

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal
open WantedExt.Biology.Epidemiology.SemiDiscreteSISStrongOrderWanted (schemeX schemeY)
open WantedExt.Biology.Epidemiology.SemiDiscreteSISExtinctionWanted (exponential_extinction)

example {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) :
    ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
      Real.log (schemeY 2 (schemeX B 2 3 1 2 (1 / 2) 1 (1 / 2)) n ω) /
        ((n : ℝ) * (1 / 2)) ≤ -(1 / 4) := by
  have h := exponential_extinction hB 2 3 1 2 (1 / 2) 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Set.mem_Ioo]) (by norm_num) (by norm_num) (by norm_num)
    (1 / 2) (by norm_num) (by norm_num)
  filter_upwards [h.1] with ω hω
  filter_upwards [hω _ (half_pos (neg_pos.mpr h.2))] with n hn
  norm_num at hn ⊢
  exact hn

example {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) :
    ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
      Real.log (schemeY 2 (schemeX B 2 5 1 3 1 1 (3 / 4)) n ω) /
        ((n : ℝ) * (3 / 4)) ≤ -(1 / 2) := by
  have h := exponential_extinction hB 2 5 1 3 1 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Set.mem_Ioo]) (by norm_num) (by norm_num) (by norm_num)
    (3 / 4) (by norm_num) (by norm_num)
  filter_upwards [h.1] with ω hω
  filter_upwards [hω _ (half_pos (neg_pos.mpr h.2))] with n hn
  norm_num at hn ⊢
  exact hn

end DomainsTest.Biology.Epidemiology.SemiDiscreteSISExtinction
