/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.InformationTheory.FiniteEntropy

@[expose] public section

namespace WantedExt.Biology.JensenShannonSpecificityWanted

open MeasureTheory InformationTheory
open scoped BigOperators ENNReal

/-- Jensen–Shannon divergence in bits between `p` and the one-hot profile at `j`,
using their equal-weight mixture as the reference measure for both KL divergences. -/
noncomputable def oneHotJSD {α : Type*} [MeasurableSpace α] (p : PMF α) (j : α) : ℝ≥0∞ :=
  let m := (1 / 2 : ℝ≥0∞) • (p.toMeasure + (PMF.pure j).toMeasure)
  (klDiv p.toMeasure m / ENNReal.ofReal (Real.log 2) +
    klDiv (PMF.pure j).toMeasure m / ENNReal.ofReal (Real.log 2)) / 2

/-- The scalar closed form in bits; the product at share zero is zero. -/
noncomputable def oneHotClosedForm (t : ℝ) : ℝ :=
  1 + (t * Real.logb 2 t - (1 + t) * Real.logb 2 (1 + t)) / 2

/-- The CaCTS specificity score `-log₁₀ JSD`, with value infinity at zero divergence.
`surprisal` supplies the zero branch; division by `log₂ 10` converts bits to base ten. -/
noncomputable def specificityScore {α : Type*} [MeasurableSpace α] (p : PMF α) (j : α) : ℝ≥0∞ :=
  surprisal (oneHotJSD p j) / ENNReal.ofReal (Real.logb 2 10)

/-- For nonnegative mean expression on a finite set of groups with positive total,
let `p` be its normalized profile and `j` the selected group. Singletons are measurable,
and the choice of `j` makes the group type nonempty. Jensen–Shannon divergence against
`PMF.pure j` is finite and equals `oneHotClosedForm pⱼ` in bits, with `0 log₂ 0 = 0`.
It depends only on `pⱼ`, strictly decreases on `[0, 1]` from one to zero, and its
base-ten specificity score orders profiles exactly by their share in group `j`,
including ties. The score is infinite exactly when that share is one, equivalently
when all expression outside `j` is zero.

Source for the score definition: J. Reddy et al., "Predicting master transcription factors
from pan-cancer expression data", Science Advances 7 (2021), eabf6123, Methods,
"The CaCTS algorithm", https://doi.org/10.1126/sciadv.abf6123.
The closed form and ranking equivalence are derived consequences of this definition. -/
public theorem_wanted jensenShannon_specificity_oneHot (α : Type*) [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (x : α → ℝ)
    (hx : ∀ k, 0 ≤ x k) (htotal : 0 < ∑ k, x k) (p : PMF α)
    (hp : ∀ k, (p k).toReal = x k / ∑ l, x l) (j : α) :
    let t := (p j).toReal
    (oneHotJSD p j ≠ ∞ ∧ (oneHotJSD p j).toReal = oneHotClosedForm t) ∧
    (∀ q : PMF α, (q j).toReal = t → oneHotJSD q j = oneHotJSD p j) ∧
    StrictAntiOn oneHotClosedForm (Set.Icc 0 1) ∧
    oneHotClosedForm 0 = 1 ∧ oneHotClosedForm 1 = 0 ∧
    (t = 0 → oneHotJSD p j = 1) ∧ (t = 1 → oneHotJSD p j = 0) ∧
    (∀ q : PMF α,
      (oneHotJSD q j < oneHotJSD p j ↔ t < (q j).toReal) ∧
      (specificityScore p j ≤ specificityScore q j ↔ t ≤ (q j).toReal) ∧
      (specificityScore p j < specificityScore q j ↔ t < (q j).toReal) ∧
      (specificityScore p j = specificityScore q j ↔ t = (q j).toReal)) ∧
    (specificityScore p j = ∞ ↔ t = 1) ∧
    (specificityScore p j = ∞ ↔ ∀ k, k ≠ j → x k = 0)

end WantedExt.Biology.JensenShannonSpecificityWanted
