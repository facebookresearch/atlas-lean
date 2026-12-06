/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.PairwiseCompetition
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Minimal selective concentration and the selective window
-/

@[expose] public section

namespace WantedExt.Biology.MinimalSelectiveConcentrationWanted

/-- The resistant strain's frequency in a two-strain competition. -/
noncomputable def resistantFrequency (N_R N_S : ℕ → ℝ) (t : ℕ) : ℝ :=
  N_R t / (N_R t + N_S t)

/-- **Minimal selective concentration (MSC).** For a resistant strain competing with its
isogenic susceptible strain, assume nonnegative susceptible MIC, strictly larger resistant MIC,
positive resistance cost `δ`, `s 0 = -δ`, continuity and strict increase of `s` on the closed
susceptible-MIC interval, and positive selection at its upper endpoint. There is a unique
interior zero `MSC`. Selection is negative below MSC and positive above it up to and including
the susceptible MIC. Under the positive-abundance, constant-fitness recurrence of
`Domains.Biology.PopulationGenetics.PairwiseCompetition.selection_coefficient_pairwise_competition`,
the resistant frequency strictly decreases or increases, respectively, with generation count.

If selection is also positive between the two MICs, the selective concentrations below the
resistant MIC are exactly `(MSC, MIC_res)`, strictly containing `(MIC_susc, MIC_res)`; competition
frequency increases throughout this extended window. No upper-interval monotonicity is assumed.

The source defines the MSC as the `s = 0` intercept and states qualitatively, in its Discussion,
that lowering the cost lowers the MSC. The `δ / β` approximation and the proportional scaling below
are elementary consequences of the affine model. The approximation is quantified: error at most `ε`
within any positive radius of MSC (restricted to the susceptible-MIC interval), with positive slope
`β`, gives `|MSC - δ / β| ≤ ε / β`. In the exact affine specialization on that interval,
`MSC = δ / β`. For another affine model with the same slope and smaller positive cost `δ'`, its zero
`MSC'` equals `(δ' / δ) * MSC`, and is strictly smaller when the cost is strictly smaller.

Source: E. Gullberg, S. Cao, O. G. Berg, C. Ilbäck, L. Sandegren, D. Hughes and D. I. Andersson,
*Selection of resistant bacteria at very low antibiotic concentrations*, PLoS Pathogens 7 (2011),
e1002158, Results, Materials and Methods ("Competition experiments") and Discussion,
https://doi.org/10.1371/journal.ppat.1002158. -/
public theorem_wanted minimal_selective_concentration
    (s : ℝ → ℝ) (MIC_susc MIC_res δ : ℝ)
    (hMIC_susc : 0 ≤ MIC_susc) (hMIC : MIC_susc < MIC_res)
    (hδ : 0 < δ) (hcost : s 0 = -δ)
    (hcontinuous : ContinuousOn s (Set.Icc 0 MIC_susc))
    (hincreasing : StrictMonoOn s (Set.Icc 0 MIC_susc))
    (hendpoint : 0 < s MIC_susc) :
    ∃ MSC : ℝ,
      MSC ∈ Set.Ioo 0 MIC_susc ∧
      s MSC = 0 ∧
      (∀ c ∈ Set.Icc 0 MIC_susc, s c = 0 → c = MSC) ∧
      (∀ c ∈ Set.Ico 0 MSC, s c < 0) ∧
      (∀ c ∈ Set.Ioc MSC MIC_susc, 0 < s c) ∧
      ((∀ c ∈ Set.Ioo MIC_susc MIC_res, 0 < s c) →
        {c | c ∈ Set.Ico 0 MIC_res ∧ 0 < s c} = Set.Ioo MSC MIC_res ∧
        Set.Ioo MIC_susc MIC_res ⊂ Set.Ioo MSC MIC_res) ∧
      (∀ (c : ℝ) (N_R N_S : ℕ → ℝ) (w_R w_S : ℝ),
        (∀ t, 0 < N_R t) → (∀ t, 0 < N_S t) →
        0 < w_R → 0 < w_S → w_R / w_S = Real.exp (s c) →
        (∀ t, N_R (t + 1) / N_S (t + 1) =
          (w_R / w_S) * (N_R t / N_S t)) →
        (c ∈ Set.Ico 0 MSC → StrictAnti (resistantFrequency N_R N_S)) ∧
        (c ∈ Set.Ioc MSC MIC_susc → StrictMono (resistantFrequency N_R N_S)) ∧
        ((∀ c ∈ Set.Ioo MIC_susc MIC_res, 0 < s c) →
          c ∈ Set.Ioo MSC MIC_res → StrictMono (resistantFrequency N_R N_S))) ∧
      (∀ β ε r : ℝ, 0 < β → 0 ≤ ε → 0 < r →
        (∀ c ∈ Set.Icc 0 MIC_susc, |c - MSC| ≤ r →
          |s c - (-δ + β * c)| ≤ ε) →
        |MSC - δ / β| ≤ ε / β) ∧
      (∀ β : ℝ, 0 < β →
        (∀ c ∈ Set.Icc 0 MIC_susc, s c = -δ + β * c) →
        MSC = δ / β ∧
        ∀ δ' MSC' : ℝ, 0 < δ' → δ' ≤ δ → -δ' + β * MSC' = 0 →
          MSC' = δ' / β ∧ MSC' = (δ' / δ) * MSC ∧
          MSC' ≤ MSC ∧ (δ' < δ → MSC' < MSC))

end WantedExt.Biology.MinimalSelectiveConcentrationWanted
