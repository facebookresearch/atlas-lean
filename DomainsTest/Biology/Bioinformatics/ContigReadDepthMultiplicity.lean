/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Bioinformatics.ContigReadDepthMultiplicity

/-!
# Examples of depth-based multiplicity estimation

The two arrangements in a length-six genome put their copies at different positions. Their
average depths coincide even though their replicon counts and within-replicon multiplicities
differ. The median examples count positions even when their depths repeat.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace DomainsTest.Biology.Bioinformatics.ContigReadDepthMultiplicity

open Domains.Biology.Bioinformatics.ContigReadDepthMultiplicity
open Cslib.Bioinformatics.Assembly.ReadDepthMultiplicity
open Filter MeasureTheory Topology

-- For one length-two read there are six start positions: four hits on the two pooled bases.
example : (∑ x : Fin 6, contigDepth 2 (fun _ : Fin 1 => x) (![0, 3] : Fin 2 → Fin 6)) = 4 := by
  decide

-- Three reads of length two on six bases give single-copy mean depth one.
example : meanCollapsedDepth 3 2 1 2 (fun _ => (![0, 3] : Fin 2 → Fin 6)) = 2 := by
  have h := meanCollapsedDepth_eq (N := 3) (show 2 ≤ 6 by decide) 1 2
    (fun _ => (![0, 3] : Fin 2 → Fin 6))
  convert h using 1
  norm_num

example : meanCollapsedDepth 3 2 1 2 (fun _ => (![0, 3] : Fin 2 → Fin 6)) =
    meanCollapsedDepth 3 2 2 1 (fun r _ => (![1, 5] : Fin 2 → Fin 6) r) :=
  meanCollapsedDepth_eq_of_copyProduct_eq (by decide) (by decide) _ _

-- Three two-copy bases outvote both a low-depth and a high-depth base.
example : let depths := Multiset.replicate 3 (10 : ℝ) + {5, 85}
    depths.midpointMedian = 10 ∧ round (10 / depths.midpointMedian) = 1 := by
  simpa only [show 2 * (5 : ℝ) = 10 by norm_num] using
    twoCopyMajority_median_failure (D := 5) (j := 3) (by norm_num) ({5, 85} : Multiset ℝ) (by simp)

-- A two-copy majority in an even sample fixes both central order statistics.
example : let depths := Multiset.replicate 3 (6 : ℝ) + {1}
    depths.midpointMedian = 6 ∧ round (6 / depths.midpointMedian) = 1 := by
  simpa only [show 2 * (3 : ℝ) = 6 by norm_num] using
    twoCopyMajority_median_failure (D := 3) (j := 3) (by norm_num) ({1} : Multiset ℝ) (by simp)

-- At the upper boundary of the half-unit window, rounding does not recover two.
example : round ((5 : ℝ) / 2) ≠ 2 := by
  rw [ne_eq, round_eq_iff, Set.mem_Ico]
  norm_num

-- A bad first observation does not prevent consistency. Subsequent depths grow with coverage.
example (μ : Measure Bool) [IsProbabilityMeasure μ] :
    let D := fun m : ℕ => (m : ℝ) + 1
    let d := fun (m : ℕ) (b : Bool) => if m = 0 ∧ b = true then 0 else 2 * D m
    Tendsto (fun m => μ.real {b | round (d m b / D m) = 2}) atTop (𝓝 1) := by
  intro D d
  have hD (m : ℕ) : 0 < D m := by dsimp [D]; positivity
  apply (roundedRatio_consistent μ 2 D hD d (fun m _ => D m) (fun _ => .of_discrete)
    (fun _ => measurable_const) ?_ ?_).2
  · rw [tendstoInMeasure_iff_dist]
    intro ε hε
    refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨1, fun m hm => ?_⟩)
    have hm0 : m ≠ 0 := by omega
    simp [d, hm0, (hD m).ne', hε.not_ge]
  · rw [tendstoInMeasure_iff_dist]
    intro ε hε
    simp [div_self (hD _).ne', hε.not_ge]

end DomainsTest.Biology.Bioinformatics.ContigReadDepthMultiplicity
