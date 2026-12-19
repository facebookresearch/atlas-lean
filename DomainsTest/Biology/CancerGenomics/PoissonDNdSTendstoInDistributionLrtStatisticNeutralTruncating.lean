/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.PoissonDNdSTendstoInDistributionLrtStatisticNeutralTruncating

/-!
# Chi-square calibration for a two-class Poisson dN/dS model

The two substitution classes have different relative rates and different site counts.
-/

open MeasureTheory ProbabilityTheory Filter
open Domains.Biology.CancerGenomics.PoissonDNdS
open WantedExt.Biology.CancerGenomics.PoissonDNdSWanted

@[expose] public section

namespace DomainsTest.Biology.CancerGenomics.PoissonDNdS

private def sites (c : Fin 2 × Impact) : ℕ :=
  c.1.val + match c.2 with
    | .synonymous => 4
    | .missense => 3
    | .nonsense => 2
    | .essentialSplice => 1

private def rates (i : Fin 2) : ℝ := (i.val : ℝ) + 1

private noncomputable def neutralParameter : Params (Fin 2) 0 where
  t := 1 / 2
  r := rates
  ω _ := 1
  t_pos := by norm_num
  r_pos i := by unfold rates; positivity
  r_ref := by norm_num [rates]
  ω_pos _ := one_pos
  ω_syn := rfl

local instance : IsProbabilityMeasure (chiSquareMeasure 2) :=
  isProbabilityMeasure_chiSquareMeasure (by decide)

example :
    TendstoInDistribution
      (fun (m : ℕ) n => lrtStatistic (m • sites) n (neutral (i₀ := (0 : Fin 2))) truncating)
      atTop (id : ℝ → ℝ) (fun m => countLaw (m • sites) neutralParameter) (chiSquareMeasure 2) := by
  apply tendstoInDistribution_lrtStatistic_neutral_truncating sites
  · rintro ⟨i, k⟩
    cases k <;> simp [sites]
  · exact (mem_neutral_iff _).2 (fun _ => rfl)
  · exact ⟨measurable_id.aemeasurable, Measure.map_id⟩

end DomainsTest.Biology.CancerGenomics.PoissonDNdS
