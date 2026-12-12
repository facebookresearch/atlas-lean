/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Minimum-probability indeterminate class for a target accuracy

Measurements `r ∈ Ω` have density `P r` for positive and `N r` for negative samples with respect to
a reference measure `ν`, both assigning zero mass to single points; with prevalence `p`, a
test sample has density `Q = p P + (1 - p) N` (`mixture`). A classification partitions `Ω`, up to
null sets, into positive, negative and indeterminate domains `D_P, D_N, D_h` (`Classification`).
The error rate `E[D_P, D_N] = ∫_{D_P} (1 - p) N + ∫_{D_N} p P` (`errorRate`) does not count
indeterminates, and the accuracy restricted to the classified samples is `L = 1 - E / ∫_D Q`,
`D = D_P ∪ D_N` (`accuracy`). The local accuracy of the binary rule is
`Z⋆ r = max (p P r) ((1 - p) N r) / Q r` (`localAccuracy`).

Source: P. N. Patrone, P. Bedekar, N. Pisanic, Y. C. Manabe, D. L. Thomas, C. D. Heaney and
A. J. Kearsley, "Optimal decision theory for diagnostic testing: minimizing indeterminate classes
with applications to saliva-based SARS-CoV-2 antibody assays", Mathematical Biosciences 351 (2022),
108858, Eqs. (3)–(14) and Lemma 1 with its proof, <https://doi.org/10.1016/j.mbs.2022.108858>.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.IndeterminateClassMinimizationWanted

open MeasureTheory Set

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The density `Q = p P + (1 - p) N` of a test sample, for prevalence `p` and the densities `P`
of positive and `N` of negative samples. -/
def mixture (p : ℝ) (P N : Ω → ℝ) (r : Ω) : ℝ := p * P r + (1 - p) * N r

/-- The local accuracy `Z⋆ = max (p P) ((1 - p) N) / Q` of the binary rule at the measurement
`r`. -/
noncomputable def localAccuracy (p : ℝ) (P N : Ω → ℝ) (r : Ω) : ℝ :=
  max (p * P r) ((1 - p) * N r) / mixture p P N r

/-- A classification of `Ω`, up to `ν`-null sets, into positive, negative and indeterminate
measurable domains. -/
structure Classification (ν : Measure Ω) where
  /-- The positive domain `D_P`. -/
  pos : Set Ω
  /-- The negative domain `D_N`. -/
  neg : Set Ω
  /-- The indeterminate domain `D_h`. -/
  ind : Set Ω
  measurable_pos : MeasurableSet pos
  measurable_neg : MeasurableSet neg
  measurable_ind : MeasurableSet ind
  aedisjoint_pos_neg : AEDisjoint ν pos neg
  aedisjoint_pos_ind : AEDisjoint ν pos ind
  aedisjoint_neg_ind : AEDisjoint ν neg ind
  ae_cover : (pos ∪ neg ∪ ind : Set Ω) =ᵐ[ν] univ

/-- The error rate `E[D_P, D_N] = ∫_{D_P} (1 - p) N + ∫_{D_N} p P`: the mass of negative samples
classified positive plus that of positive samples classified negative. -/
noncomputable def errorRate (ν : Measure Ω) (p : ℝ) (P N : Ω → ℝ) (DP DN : Set Ω) : ℝ :=
  (∫ r in DP, (1 - p) * N r ∂ν) + ∫ r in DN, p * P r ∂ν

/-- The probability `∫_D Q` that a test sample is classified, for the classified domain
`D = D_P ∪ D_N`. -/
noncomputable def classifiedMass (ν : Measure Ω) (p : ℝ) (P N : Ω → ℝ) (DP DN : Set Ω) : ℝ :=
  ∫ r in DP ∪ DN, mixture p P N r ∂ν

/-- The accuracy `L = 1 - E / ∫_D Q` of the classified samples. -/
noncomputable def accuracy (ν : Measure Ω) (p : ℝ) (P N : Ω → ℝ) (DP DN : Set Ω) : ℝ :=
  1 - errorRate ν p P N DP DN / classifiedMass ν p P N DP DN

/-- The classification `c` has classified samples of accuracy exactly `X`:
`p ∫_{D_P} P + (1 - p) ∫_{D_N} N = X ∫_D Q`, where the classified region has positive probability
(otherwise the accuracy of the classified samples is undefined). -/
def HasAccuracy (ν : Measure Ω) (p : ℝ) (P N : Ω → ℝ) (c : Classification ν) (X : ℝ) : Prop :=
  0 < classifiedMass ν p P N c.pos c.neg ∧
    p * (∫ r in c.pos, P r ∂ν) + (1 - p) * (∫ r in c.neg, N r ∂ν) =
      X * classifiedMass ν p P N c.pos c.neg

/-- The classified region `Ω ∖ ({Z⋆ < Z₀} ∪ C)` of the threshold `Z₀` and the level-set part `C`. -/
def classifiedRegion (p : ℝ) (P N : Ω → ℝ) (Z₀ : ℝ) (C : Set Ω) : Set Ω :=
  ({r | localAccuracy p P N r < Z₀} ∪ C)ᶜ

/-- The threshold equations of the theorem for `(Z₀, C)` and the target accuracy `X`: `C` is a
measurable subset of the level set `{Z⋆ = Z₀}`, the classified region has positive probability,
and `∫_D (Z⋆ - X) Q = 0` on it. -/
def IsThresholdSolution (ν : Measure Ω) (p : ℝ) (P N : Ω → ℝ) (X Z₀ : ℝ) (C : Set Ω) : Prop :=
  MeasurableSet C ∧ C ⊆ {r | localAccuracy p P N r = Z₀} ∧
    0 < ∫ r in classifiedRegion p P N Z₀ C, mixture p P N r ∂ν ∧
    ∫ r in classifiedRegion p P N Z₀ C,
      (localAccuracy p P N r - X) * mixture p P N r ∂ν = 0

/-- **Minimum-probability indeterminate class for a target accuracy** (Patrone et al.).
Let `P, N` be nonnegative measurable probability densities with respect to a measure `ν`, each
assigning zero mass to every single point, and `p ∈ [0, 1]` the prevalence. Let
`(D_P⋆, D_N⋆)` be a measurable binary partition with `{p P > (1 - p) N} ⊆ D_P⋆` and
`{(1 - p) N > p P} ⊆ D_N⋆` up to null sets (the tie set split in any way).

1. (Binary optimum) The error `E` among classifications with no indeterminate class is minimized
   by `(D_P⋆, D_N⋆)`.
2. Let `X` be a target accuracy with `L[D_P⋆, D_N⋆] < X`, and suppose `Z⋆ > X` on a set of
   positive measure. Then there are `Z₀` and `C` with `IsThresholdSolution`. For every such
   pair, the classification with `D_h = {Z⋆ < Z₀} ∪ C`, `D_P = D_P⋆ ∖ D_h` and
   `D_N = D_N⋆ ∖ D_h` has classified samples of accuracy exactly `X`, and among all
   classifications whose classified samples have accuracy exactly `X` it minimizes the
   probability `∫_{D_h} Q` of the indeterminate class. Moreover `Z⋆ ≤ Z₀` on `D_h` and
   `Z⋆ ≥ Z₀` on the classified region, up to null sets.

Source: Patrone et al. (2022), Eqs. (3)–(14) and Lemma 1,
<https://doi.org/10.1016/j.mbs.2022.108858>. -/
theorem_wanted minimum_indeterminate_class_for_target_accuracy
    (ν : Measure Ω) {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) {P N : Ω → ℝ}
    (hPm : Measurable P) (hNm : Measurable N) (hP₀ : ∀ r, 0 ≤ P r) (hN₀ : ∀ r, 0 ≤ N r)
    (hPi : Integrable P ν) (hNi : Integrable N ν) (hP₁ : ∫ r, P r ∂ν = 1)
    (hN₁ : ∫ r, N r ∂ν = 1) (hPpt : ∀ a, ∫ r in {a}, P r ∂ν = 0)
    (hNpt : ∀ a, ∫ r in {a}, N r ∂ν = 0) {DPs DNs : Set Ω} (hDPs : MeasurableSet DPs)
    (hDNs : MeasurableSet DNs) (hdis : Disjoint DPs DNs) (hcov : DPs ∪ DNs = univ)
    (hPs : {r | (1 - p) * N r < p * P r} ≤ᵐ[ν] DPs)
    (hNs : {r | p * P r < (1 - p) * N r} ≤ᵐ[ν] DNs) :
    (∀ c : Classification ν, c.ind =ᵐ[ν] (∅ : Set Ω) →
      errorRate ν p P N DPs DNs ≤ errorRate ν p P N c.pos c.neg) ∧
    ∀ X : ℝ, accuracy ν p P N DPs DNs < X →
      0 < ν {r | X < localAccuracy p P N r} →
      (∃ (Z₀ : ℝ) (C : Set Ω), IsThresholdSolution ν p P N X Z₀ C) ∧
      ∀ (Z₀ : ℝ) (C : Set Ω), IsThresholdSolution ν p P N X Z₀ C →
        ∃ c : Classification ν,
          c.ind = {r | localAccuracy p P N r < Z₀} ∪ C ∧ c.pos = DPs \ c.ind ∧
            c.neg = DNs \ c.ind ∧ HasAccuracy ν p P N c X ∧
            (∀ c' : Classification ν, HasAccuracy ν p P N c' X →
              ∫ r in c.ind, mixture p P N r ∂ν ≤ ∫ r in c'.ind, mixture p P N r ∂ν) ∧
            (∀ᵐ r ∂ν, r ∈ c.ind → localAccuracy p P N r ≤ Z₀) ∧
            (∀ᵐ r ∂ν, r ∈ classifiedRegion p P N Z₀ C → Z₀ ≤ localAccuracy p P N r)

end WantedExt.Biology.Epidemiology.IndeterminateClassMinimizationWanted
