/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.JQCompact.Chop

@[expose] public section

/-! # The capped admissible set for the Case I.1 reduction

The reduction's moves stay in the parameters with raised intercept `cᵢ ≤ rᵢ(aᵢ)`, the curve's
value at its knot `aᵢ`. This file intersects the admissible feasible parameters of
`JQCompact.Chop` with these finitely many closed linear constraints:

* `chopCapped r a r₀ = chopAdmissible r a r₀ ∩ {x | ∀ i, cᵢ ≤ rᵢ(aᵢ)}`;
* `isCompact_chopCapped`, `exists_lexMax_chop_capped`: under the hypotheses of
  `isCompact_chopCapped`, a nonempty capped set has a lexicographic maximizer.
* `base_mem_chopCapped`, `exists_lexMax_chop_capped_of_base`: if the base curves are also
  nondecreasing up to their knots and the base parameters satisfy (C0), the base point witnesses
  nonemptiness.

Criticality of the maximizer is not claimed.

Source: Jin, Lu, Qi, Tang and Xiao, arXiv:1811.00763v1, §4.3 (proof of Lemma 7, Case I.1).
-/

open MeasureTheory Set Filter Topology

namespace MathlibExt.GameTheory.MechanismDesign.JQCompact

variable {n : ℕ} (r : Fin n → ℝ → ℝ) (a : Fin n → ℝ) (r₀ : ℝ)

/-- Admissible feasible parameters with `cᵢ ≤ rᵢ(aᵢ)`. -/
def chopCapped : Set (Fin n → ℝ × ℝ) :=
  chopAdmissible r a r₀ ∩ {x | ∀ i, (x i).1 ≤ r i (a i)}

/-- The linear cap constraint `{x : Fin n → ℝ × ℝ | ∀ i, (x i).1 ≤ r i (a i)}` is closed. -/
theorem isClosed_setOf_cap : IsClosed {x : Fin n → ℝ × ℝ | ∀ i, (x i).1 ≤ r i (a i)} := by
  simp only [ofPred_forall]
  exact isClosed_iInter fun i =>
    isClosed_le ((continuous_apply i).fst) continuous_const

variable {r a}
variable (hc : ∀ i, ContinuousOn (r i) (Icc 0 1)) (ha : ∀ i, a i ∈ Ioo (0 : ℝ) 1)
include hc ha

/-- For continuous `r i` on `[0, 1]` with `r i 0 ≥ 0`, `r i 1 ≥ 0`, `a i ∈ (0, 1)`, and `r₀ ≥
0`, the capped admissible set `chopCapped r a r₀` is compact. -/
theorem isCompact_chopCapped (hr₀ : 0 ≤ r₀) (h1 : ∀ i, 0 ≤ r i 1) (h0 : ∀ i, 0 ≤ r i 0) :
    IsCompact (chopCapped r a r₀) :=
  (isCompact_chopAdmissible r₀ hc ha hr₀ h1 h0).inter_right (isClosed_setOf_cap r a)

/-- **Lexicographic maximizer over the capped set.** Under the compactness hypotheses of
`isCompact_chopCapped`, if `chopCapped r a r₀` is nonempty then there exists `x ∈ chopCapped r a
r₀` maximizing `(r₀ + ∑ i, (x i).1, r₀ + ∑ i, (x i).2)` lexicographically. -/
theorem exists_lexMax_chop_capped (hr₀ : 0 ≤ r₀) (h1 : ∀ i, 0 ≤ r i 1) (h0 : ∀ i, 0 ≤ r i 0)
    (hne : (chopCapped r a r₀).Nonempty) :
    ∃ x ∈ chopCapped r a r₀, ∀ y ∈ chopCapped r a r₀,
      r₀ + ∑ i, (y i).1 < r₀ + ∑ i, (x i).1 ∨
        (r₀ + ∑ i, (y i).1 = r₀ + ∑ i, (x i).1 ∧ r₀ + ∑ i, (y i).2 ≤ r₀ + ∑ i, (x i).2) :=
  exists_lexMax (isCompact_chopCapped r₀ hc ha hr₀ h1 h0) hne
    (Continuous.continuousOn (by fun_prop)) (Continuous.continuousOn (by fun_prop))

omit hc ha in
/-- If every `rᵢ(0) ≥ 0`, every `aᵢ ≥ 0`, each `rᵢ` is nondecreasing on `[0, aᵢ]`, and the base
parameters satisfy (C0), then the base point belongs to `chopCapped r a r₀`. -/
theorem base_mem_chopCapped (h0 : ∀ i, 0 ≤ r i 0) (ha0 : ∀ i, 0 ≤ a i)
    (hmono : ∀ i, MonotoneOn (r i) (Icc 0 (a i)))
    (hfeas : ChopFeasible r a r₀ fun i => (r i 0, 0)) :
    (fun i => (r i 0, (0 : ℝ))) ∈ chopCapped r a r₀ :=
  ⟨base_mem_chopAdmissible r₀ h0 hfeas, fun i =>
    hmono i ⟨le_rfl, ha0 i⟩ ⟨ha0 i, le_rfl⟩ (ha0 i)⟩

/-- **Capped lexicographic maximizer from a feasible base instance.** For continuous `r i` on
`[0, 1]` with `r i 0 ≥ 0`, `r i 1 ≥ 0`, `a i ∈ (0, 1)`, `r i` monotone on `[0, a i]`, `r₀ ≥ 0`,
and feasible base parameters `fun i => (r i 0, 0)`, there exists `x ∈ chopCapped r a r₀` that
maximizes `r₀ + ∑ i, (x i).1` and, among ties, maximizes `r₀ + ∑ i, (x i).2`.

Source: Y. Jin, P. Lu, Q. Qi, Z. G. Tang and T. Xiao, Proc. 51st STOC (2019), pp. 674–685;
arXiv:1811.00763v1, §4.3, Case I.1, for the reduction; the capped compactness argument is
derived here. -/
theorem exists_lexMax_chop_capped_of_base (hr₀ : 0 ≤ r₀) (h1 : ∀ i, 0 ≤ r i 1)
    (h0 : ∀ i, 0 ≤ r i 0) (hmono : ∀ i, MonotoneOn (r i) (Icc 0 (a i)))
    (hfeas : ChopFeasible r a r₀ fun i => (r i 0, 0)) :
    ∃ x ∈ chopCapped r a r₀, ∀ y ∈ chopCapped r a r₀,
      r₀ + ∑ i, (y i).1 < r₀ + ∑ i, (x i).1 ∨
        (r₀ + ∑ i, (y i).1 = r₀ + ∑ i, (x i).1 ∧ r₀ + ∑ i, (y i).2 ≤ r₀ + ∑ i, (x i).2) :=
  exists_lexMax_chop_capped r₀ hc ha hr₀ h1 h0
    ⟨_, base_mem_chopCapped r₀ h0 (fun i => (ha i).1.le) hmono hfeas⟩

end MathlibExt.GameTheory.MechanismDesign.JQCompact
