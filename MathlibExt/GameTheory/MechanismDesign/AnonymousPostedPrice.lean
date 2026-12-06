/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Probability.CDF

@[expose] public section

/-! # Revenue at an anonymous posted price

A seller offers one item at the same price to every bidder. The seller collects that price
once if any bidder accepts, regardless of who receives the item. Acceptance at equality
matters: the probability of no sale involves the *strict* lower tail of each value,
even if the marginal law has a point mass at the price.

Source for the mechanism: Alaei, Hartline, Niazadeh, Pountourakis and Yuan, “Optimal auctions
vs. anonymous pricing”, *Games and Economic Behavior* 118 (2019), §2. Here the sale probability
and the expected receipt are derived for finitely many bidders with independent values, under
the product of arbitrary real marginal probability laws. The pointwise monotonicity of the
receipt and the coupling comparison need no independence.
-/

open Set MeasureTheory

namespace MathlibExt.GameTheory.MechanismDesign.SingleItemPricing

/-- **Receipt at a common posted price.** On a value profile `v : ι → ℝ` and a common price
`p : ℝ`, the seller's receipt is `p`, collected once, if some bidder's value is at least `p`
(a tie `v i = p` accepts the offer), and `0` otherwise. Which bidder receives the item does
not matter. -/
noncomputable def anonymousReceipt {ι : Type*} (p : ℝ) (v : ι → ℝ) : ℝ := by
  classical
  exact if ∃ i, p ≤ v i then p else 0

/-- **Sale probability at a common price under independent values.** Let finitely many bidders
`ι` have independent values, bidder `i`'s value having probability law `μ i` on `ℝ`, so that
the profile law is the product `Measure.pi μ`. At a common price `p`, the sale event
`{v | ∃ i, p ≤ v i}` (some value at least `p`, ties accepting) has probability
`1 - ∏ i, μ i ((-∞, p))`. Each factor is a strict refusal probability `μ i (Iio p)`, not a
right-continuous CDF value `μ i ((-∞, p])`; the two differ when `μ i` has an atom at `p`.
Independence is needed: if two bidders always have the same value, uniform on `{0, 2}`, a sale
at price `1` has probability `1 / 2`, while the product formula gives `3 / 4`. -/
theorem anonymousSaleProbability_eq {ι : Type*} [Fintype ι] (μ : ι → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] (p : ℝ) :
    (Measure.pi μ).real {v | ∃ i, p ≤ v i} = 1 - ∏ i, (μ i).real (Iio p) := by
  classical
  let N := univ.pi (fun _ : ι => Iio p)
  have hm : MeasurableSet N :=
    MeasurableSet.pi (Set.to_countable _) (fun _ _ => measurableSet_Iio)
  have hsale : {v : ι → ℝ | ∃ i, p ≤ v i} = Nᶜ := by
    ext v
    simp [N, Set.mem_pi]
  rw [hsale, measureReal_compl hm]
  simp [N, measureReal_def, ENNReal.toReal_prod]

/-- **Expected receipt at a common price under independent values.** Let finitely many bidders
`ι` have independent values, bidder `i`'s value having probability law `μ i` on `ℝ` (profile law
`Measure.pi μ`). For every real common price `p`, ties accepting, the expected receipt
`∫ v, anonymousReceipt p v` is `p * (1 - ∏ i, μ i ((-∞, p)))`: the price times the probability
that not every value is strictly below `p`. No density, regularity, identical-distribution or
non-atomicity assumption is needed. -/
theorem expectedAnonymousRevenue_eq {ι : Type*} [Fintype ι] (μ : ι → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] (p : ℝ) :
    ∫ v, anonymousReceipt p v ∂Measure.pi μ = p * (1 - ∏ i, (μ i).real (Iio p)) := by
  classical
  let S := {v : ι → ℝ | ∃ i, p ≤ v i}
  have hm : MeasurableSet S := by
    have he : S = ⋃ i : ι, {v : ι → ℝ | p ≤ v i} := by ext; simp [S]
    rw [he]
    exact MeasurableSet.iUnion (fun i => measurableSet_le measurable_const (measurable_pi_apply i))
  have hrec : anonymousReceipt (ι := ι) p = S.indicator (fun _ => p) := by
    funext v
    by_cases h : ∃ i, p ≤ v i <;> simp [anonymousReceipt, indicator, S, h]
  rw [hrec, integral_indicator_const p hm, smul_eq_mul, mul_comm, ← anonymousSaleProbability_eq]

/-- **The CDF form when no law has an atom at the price.** Let finitely many bidders `ι` have
independent values with probability laws `μ i` on `ℝ` (profile law `Measure.pi μ`). If no `μ i`
has an atom at the common price `p` (atoms elsewhere are allowed), the expected receipt is
`p * (1 - ∏ i, F i p)`, where `F i = ProbabilityTheory.cdf (μ i)` is the right-continuous CDF,
`F i p = μ i ((-∞, p])`. With an atom at `p` this form can be wrong: a single bidder whose value
is `p` almost surely buys, while `1 - F p = 0`. -/
theorem expectedAnonymousRevenue_eq_cdf {ι : Type*} [Fintype ι] (μ : ι → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] (p : ℝ) (hp : ∀ i, μ i {p} = 0) :
    ∫ v, anonymousReceipt p v ∂Measure.pi μ = p * (1 - ∏ i, ProbabilityTheory.cdf (μ i) p) := by
  rw [expectedAnonymousRevenue_eq]
  have he (i : ι) : (μ i).real (Iio p) = ProbabilityTheory.cdf (μ i) p := by
    rw [ProbabilityTheory.cdf_eq_real]
    exact measureReal_congr (Iio_ae_eq_Iic' (hp i))
  simp only [he]

/-- **The receipt is monotone in the values at a nonnegative price.** If `0 ≤ p`, raising values
coordinatewise (weakly, `v ≤ w`) cannot lower the seller's receipt:
`anonymousReceipt p v ≤ anonymousReceipt p w`. This is a statement about value profiles; no
probability law is involved. At a negative price it can fail, since a sale then yields `p < 0`. -/
theorem anonymousReceipt_mono {ι : Type*} {p : ℝ} (hp : 0 ≤ p) :
    Monotone (anonymousReceipt (ι := ι) p) := by
  classical
  intro v w hvw
  by_cases h : ∃ i, p ≤ v i
  · obtain ⟨i, hi⟩ := h
    simp [anonymousReceipt, show ∃ j, p ≤ v j from ⟨i, hi⟩,
      show ∃ j, p ≤ w j from ⟨i, hi.trans (hvw i)⟩]
  · simp only [anonymousReceipt, ite_eq_right h]
    split <;> simp [hp]

/-- **Higher coupled values earn at least as much.** Let `X` and `Y` be value profiles on a
common measure space `(Ω, μ)` with `X ω ≤ Y ω` coordinatewise for `μ`-almost every `ω`, and let
`0 ≤ p` be a common price. If both receipts `ω ↦ anonymousReceipt p (X ω)` and
`ω ↦ anonymousReceipt p (Y ω)` are integrable, the integral of the first is at most the
integral of the second. Neither profile needs independent coordinates. The integrability
hypotheses are stated because `μ` is an arbitrary measure; on a finite measure they hold if the
two sale events are measurable (in particular, for finitely many bidders with measurable bids),
since the receipts are bounded. -/
theorem integral_anonymousReceipt_le_of_coupling {ι Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X Y : Ω → ι → ℝ} {p : ℝ} (hp : 0 ≤ p)
    (hX : Integrable (fun ω => anonymousReceipt p (X ω)) μ)
    (hY : Integrable (fun ω => anonymousReceipt p (Y ω)) μ)
    (hXY : ∀ᵐ ω ∂μ, X ω ≤ Y ω) :
    ∫ ω, anonymousReceipt p (X ω) ∂μ ≤ ∫ ω, anonymousReceipt p (Y ω) ∂μ :=
  integral_mono_ae hX hY (hXY.mono (fun _ h => anonymousReceipt_mono hp h))

end MathlibExt.GameTheory.MechanismDesign.SingleItemPricing
