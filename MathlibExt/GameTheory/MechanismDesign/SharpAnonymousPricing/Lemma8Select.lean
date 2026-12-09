/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing.Lemma8
public import MathlibExt.GameTheory.MechanismDesign.AnonymousPricingShift

@[expose] public section

/-! # JQ Lemma 8, complete (Appendix C.3, Algorithm 4)

`lemma8_select` is Algorithm 4, lines 1–10: the threshold
`θ = sup {θ > 1 : r₀ + Σ rᵢ(min(aᵢ, hᵢ(θ))) ≥ 1}`
(`hᵢ(θ)` the selling quantile at `θ`) and cut points `zᵢ` between the right limit and the value of
`min(aᵢ, hᵢ)` at `θ`, chosen by the intermediate value theorem so that `r₀ + Σ rᵢ(zᵢ) = 1`; atoms at
`θ` are exactly where the two differ. If the set is unbounded, `r₀ + Σ rᵢ(0) = 1` and `z = 0`.

`lemma8`: for a feasible instance (`AP ≤ 1` above `1`) with the equal-revenue buyer of mass
`r₀ ≥ 1/2` and Lemma-2-shaped buyers with monopoly prices above `1`, there are cut points such
that the shifted instance (equal-revenue buyer of mass `1`, buyers without endpoint mass) is
feasible and has at least the virtual objective of the original. The source states the
objective as Myerson revenue via Fact 1; here it is the virtual objective itself.

The proofs are the public `RevenueCurveLaw.exists_cuts` and `SingleItemPricing.exists_shift`. -/

open MeasureTheory Set Filter Topology
open MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw

namespace MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing

variable {n : ℕ} {r : Fin n → ℝ → ℝ} {a : Fin n → ℝ} {r₀ : ℝ}

section Select

variable (hshape : ∀ i, Lemma2Shape (r i) (a i))
include hshape

/-- **Selection of quantile cuts normalizing the endpoint revenue sum to one.** For `n` curves
with `Lemma2Shape (r i) (a i)` and `a i < r i (a i)`, and `r₀` with `r₀ + ∑ i, r i 0 ≤ 1 ≤ r₀ +
∑ i, r i (a i)`: either `r₀ + ∑ i, r i 0 = 1`, or there exist `θ > 1` and `z : Fin n → ℝ` with
`0 ≤ z i ≤ a i`, `r₀ + ∑ i, r i (z i) = 1`, `θ * z i ≤ r i (z i)`, `r i (a i) / a i ≤ θ`
whenever `z i < a i`, and `r i w - r i (z i) ≤ θ * (w - z i)` for every `w ∈ [z i, a i]`.

Source: Y. Jin, P. Lu, Q. Qi, Z. G. Tang and T. Xiao, *Tight Approximation Ratio of Anonymous
Pricing*, Proc. 51st STOC (2019), pp. 674–685; arXiv:1811.00763v1, §4.3 (Algorithm 4, lines
1–10). -/
theorem lemma8_select (hv : ∀ i, a i < r i (a i)) (hlow : r₀ + ∑ i, r i 0 ≤ 1)
    (hhigh : 1 ≤ r₀ + ∑ i, r i (a i)) :
    r₀ + ∑ i, r i 0 = 1 ∨
      ∃ θ, 1 < θ ∧ ∃ z : Fin n → ℝ, (∀ i, 0 ≤ z i ∧ z i ≤ a i) ∧ r₀ + ∑ i, r i (z i) = 1 ∧
        (∀ i, θ * z i ≤ r i (z i)) ∧ (∀ i, z i < a i → r i (a i) / a i ≤ θ) ∧
        (∀ i, ∀ w ∈ Icc (z i) (a i), r i w - r i (z i) ≤ θ * (w - z i)) :=
  exists_cuts (fun i => (hshape i).concave) (fun i => (hshape i).cont)
    (fun i => (hshape i).zero_nonneg) (fun i => (hshape i).pos) (fun i => (hshape i).lt_one)
    (fun i => (hshape i).mono) (fun i => (hshape i).lin) hv hlow hhigh

end Select

/-! ## Lemma 8 -/

section Assemble

private lemma apRevenueAt_eq_integral' {m : ℕ} (μ : Fin m → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] (p : ℝ) :
    apRevenueAt μ p = ∫ v, SingleItemPricing.anonymousReceipt p v ∂Measure.pi μ := by
  rw [SingleItemPricing.expectedAnonymousRevenue_eq]
  rfl

private lemma isProbabilityMeasure_cons' {b : ℝ} (s : Fin n → ℝ → ℝ) (i : Fin (n + 1)) :
    IsProbabilityMeasure
      ((Fin.cons (equalRevenueLaw b) fun i => valueLaw (s i) : Fin (n + 1) → Measure ℝ) i) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · change IsProbabilityMeasure (valueLaw _); infer_instance
  · change IsProbabilityMeasure (valueLaw _); infer_instance

variable (hshape : ∀ i, Lemma2Shape (r i) (a i))
include hshape

/-- **Normalization of the equal-revenue buyer mass to one.** For `n` curves with `Lemma2Shape
(r i) (a i)` and `a i < r i (a i)`, `1 / 2 ≤ r₀`, `r₀ + ∑ i, r i 0 ≤ 1 ≤ r₀ + ∑ i, r i (a i)`,
and `apRevenueAt (Fin.cons (equalRevenueLaw r₀) (fun i => valueLaw (r i))) p ≤ 1` for all `p >
1`: there exist cuts `z : Fin n → ℝ` with `0 ≤ z i ≤ a i` such that `virtualObjective r₀ r ≤
virtualObjective 1 (fun i => shift (r i) (a i) (z i))` and `apRevenueAt (Fin.cons
(equalRevenueLaw 1) (fun i => valueLaw (shift (r i) (a i) (z i)))) p ≤ 1` for every `p > 1`.

Source: Y. Jin, P. Lu, Q. Qi, Z. G. Tang and T. Xiao, *Tight Approximation Ratio of Anonymous
Pricing*, Proc. 51st STOC (2019), pp. 674–685; arXiv:1811.00763v1, §4.3 (Lemma 8). -/
theorem lemma8 (hv : ∀ i, a i < r i (a i)) (hr₀ : 1 / 2 ≤ r₀)
    (hfeas : ∀ p, 1 < p →
      apRevenueAt (Fin.cons (equalRevenueLaw r₀) fun i => valueLaw (r i) :
        Fin (n + 1) → Measure ℝ) p
        ≤ 1) :
    ∃ z : Fin n → ℝ, (∀ i, 0 ≤ z i ∧ z i ≤ a i) ∧
      virtualObjective r₀ r ≤ virtualObjective 1 (fun i => shift (r i) (a i) (z i)) ∧
      ∀ p, 1 < p → apRevenueAt (Fin.cons (equalRevenueLaw 1) fun i =>
        valueLaw (shift (r i) (a i) (z i)) : Fin (n + 1) → Measure ℝ) p ≤ 1 := by
  have : IsProbabilityMeasure (equalRevenueLaw r₀) :=
    isProbabilityMeasure_cons' (b := r₀) r 0
  have : IsProbabilityMeasure (equalRevenueLaw 1) := isProbabilityMeasure_cons' (b := 1) r 0
  have := isProbabilityMeasure_cons' (b := r₀) r
  obtain ⟨z, hz, hobj, hf⟩ := SingleItemPricing.exists_shift (equalRevenueLaw r₀)
    (equalRevenueLaw 1) (fun i => (hshape i).concave) (fun i => (hshape i).cont)
    (fun i => (hshape i).zero_nonneg) (fun i => (hshape i).pos) (fun i => (hshape i).lt_one)
    (fun i => (hshape i).mono) (fun i => (hshape i).lin) hv hr₀
    (fun p hp => leftCDF_equalRevenueLaw (by linarith) (by linarith))
    (fun p hp => leftCDF_equalRevenueLaw zero_le_one (by linarith))
    (fun p hp => (apRevenueAt_eq_integral' _ p).symm.trans_le (hfeas p hp))
  refine ⟨z, hz, ?_, fun p hp => ?_⟩
  · have h0 : ∀ i, shift (r i) (a i) (z i) 0 = 0 := fun i =>
      shift_zero (hshape i).concave (hshape i).lt_one (hz i).1 (hz i).2 (hshape i).mono
    unfold virtualObjective vTail
    simp only [h0, Finset.sum_const_zero, add_zero]
    exact hobj
  · have := isProbabilityMeasure_cons' (b := 1) fun i => shift (r i) (a i) (z i)
    rw [apRevenueAt_eq_integral']
    exact hf p hp

end Assemble

end MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing
