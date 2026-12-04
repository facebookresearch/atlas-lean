/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation.AlaeiProgram
public import MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation.GeneralAuction
public import MathlibExt.GameTheory.MechanismDesign.AnonymousPricingOptimalBoundGeneral
import Mathlib.Tactic.Linarith

@[expose] public section

/-! # The sharp ex ante bound for arbitrary regular laws

Bidders have independent values with probability laws `μ i` on `[0, ∞)`. Atoms and unbounded
support are allowed when raw regularity holds: `SingleItemPricing.IsRegular` means concavity on
`(0, 1]` of the raw curve `R q = q P(q)` with `P(q) = sup {v | q ≤ μ [v, ∞)}` (ties accept).
Anonymous pricing at `p` earns the actual expectation `∫ anonymousReceipt p d(∏ μ)`.

* `triSale_le_acceptProb` (Lemma 3.1 of Alaei et al., for raw curves): for `q ∈ [0, 1]`, the
  triangular bidder `Tri(P(q), q)` accepts every price `p > 0` with probability at most
  `μ [p, ∞)`. Below `P(q)` this is the chord bound `revenueCurve_mul_refusal_le`; at `p = P(q)`
  the top atom is accepted inclusively and `q ≤ μ [P(q), ∞)` (`le_acceptProb_quantilePrice`); the
  triangle is not claimed to realize `μ`, only to be dominated by it.
* `sum_revenueCurve_le_alaeiRho_mul`: if `M` bounds the anonymous pricing revenue at every
  positive price, then `∑ R_i (q_i) ≤ ρ M` for every ex ante feasible `q`, and so
  `exAnteRevenue_revenueCurve_le_alaeiRho_mul`: `EAR ≤ ρ M`.
* `integral_sum_payment_le_alaeiRho_mul_law`: every ex post feasible mechanism, Bayesian incentive
  compatible on all reports and types in `[0, ∞)` and interim individually rational at type `0`,
  with integrable payments, earns at most `ρ M`. The formal IC and IR conditions use Bochner
  interim payments. To read every report slice as an ordinary expectation, require each such
  slice to be integrable; joint integrability guarantees this only almost everywhere.
-/

namespace MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation

open Set MeasureTheory Filter Topology
open MathlibExt.GameTheory.MechanismDesign.SingleParameter
open MathlibExt.GameTheory.MechanismDesign.SingleItemPricing
  (acceptProb quantilePrice revenueCurve IsRegular anonymousReceipt acceptProb_nonneg
    acceptProb_le_one quantilePrice_nonneg le_acceptProb_quantilePrice
    revenueCurve_mul_refusal_le real_Iio_eq_one_sub_acceptProb expectedAnonymousRevenue_eq)

section Law

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

/-- The top value of the triangle through `(q, R q)`: `P(q)` for `q > 0`, and `0` at `q = 0`. -/
noncomputable def lawValue (μ : Measure ℝ) (q : ℝ) : ℝ := if 0 < q then quantilePrice μ q else 0

theorem lawValue_nonneg (h0 : μ (Iio 0) = 0) {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) :
    0 ≤ lawValue μ q := by
  unfold lawValue
  split_ifs with h
  · exact quantilePrice_nonneg h0 h hq.2
  · exact le_rfl

omit [IsProbabilityMeasure μ] in
theorem lawValue_mul {q : ℝ} (hq : 0 ≤ q) : lawValue μ q * q = revenueCurve μ q := by
  unfold lawValue revenueCurve
  split_ifs with h
  · ring
  · rw [le_antisymm (not_lt.1 h) hq]; ring

/-- **Triangular domination (Alaei et al., Lemma 3.1, raw curves).** For a regular law on
`[0, ∞)`, `q ∈ [0, 1]` and `p > 0`, `Tri(P(q), q)` accepts `p` at most as often as `μ`. -/
theorem triSale_le_acceptProb (h0 : μ (Iio 0) = 0) (hreg : IsRegular μ) {q p : ℝ}
    (hq : q ∈ Icc (0 : ℝ) 1) (hp : 0 < p) : triSale (lawValue μ q) q p ≤ acceptProb μ p := by
  have ht0 := acceptProb_nonneg (μ := μ) p
  rcases eq_or_lt_of_le hq.1 with hq0 | hq0
  · rw [← hq0]; simp [triSale, lawValue, ht0]
  have hv : lawValue μ q = quantilePrice μ q := by simp [lawValue, hq0]
  rw [hv]
  set v := quantilePrice μ q
  unfold triSale
  split_ifs with hvp
  · exact ht0
  push Not at hvp
  rcases eq_or_lt_of_le hvp with hpv | hpv
  · -- the top atom: `p = P(q)`, accepted inclusively
    rw [← hpv]
    have hden : p * (1 - q) + p * q = p := by ring
    rw [hden, mul_div_cancel_left₀ _ hp.ne']
    rw [hpv]; exact le_acceptProb_quantilePrice h0 hq.2
  · -- below the top: the chord bound
    have hch := revenueCurve_mul_refusal_le h0 hreg hq0 hq.2 hp.le hpv
    have hR : revenueCurve μ q = q * v := rfl
    rw [hR] at hch
    have hvq : 0 < v * q := mul_pos (lt_trans hp hpv) hq0
    have hD : 0 < p * (1 - q) + v * q := by nlinarith [hq.2]
    rw [div_le_iff₀ hD]
    nlinarith

/-- The actual expected anonymous-pricing revenue in terms of acceptance probabilities. -/
theorem expectedAnonymousRevenue_eq_priceRev {ι : Type*} [Fintype ι] (ν : ι → Measure ℝ)
    [∀ i, IsProbabilityMeasure (ν i)] (p : ℝ) :
    ∫ v, anonymousReceipt p v ∂Measure.pi ν = priceRev (fun i => acceptProb (ν i) p) p := by
  rw [expectedAnonymousRevenue_eq, priceRev]
  simp only [real_Iio_eq_one_sub_acceptProb]

end Law

/-! ### The upper bound -/

variable {ι : Type*} [Fintype ι]

/-- **Ex ante revenue versus anonymous pricing, arbitrary regular laws.** If `c` is valid for
the triangular program and `M` bounds the actual anonymous-pricing revenue at every positive
price, then `∑ R_i (q_i) ≤ c M` for every ex ante feasible `q`. -/
theorem sum_revenueCurve_le_mul (ν : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)]
    (h0 : ∀ i, ν i (Iio 0) = 0) (hreg : ∀ i, IsRegular (ν i)) {c : ℝ}
    (hc : IsTriangularAPBound c) {M : ℝ}
    (hM : ∀ p, 0 < p → ∫ v, anonymousReceipt p v ∂Measure.pi ν ≤ M)
    {q : ι → ℝ} (hq : IsExAnteFeasible q) :
    ∑ i, revenueCurve (ν i) (q i) ≤ c * M := by
  classical
  set e := Fintype.equivFin ι
  set n := Fintype.card ι
  have hqi := hq.mem_Icc
  set vb : Fin n → ℝ := fun k => lawValue (ν (e.symm k)) (q (e.symm k))
  set qb : Fin n → ℝ := fun k => q (e.symm k)
  have hvb0 : ∀ k, 0 ≤ vb k := fun k => lawValue_nonneg (h0 _) (hqi _)
  have hqb0 : ∀ k, 0 ≤ qb k := fun k => (hqi _).1
  have hsum : ∑ k, qb k = ∑ i, q i := e.symm.sum_comp q
  have hobj : ∑ k, vb k * qb k = ∑ i, revenueCurve (ν i) (q i) := by
    have : ∀ i, lawValue (ν i) (q i) * q i = revenueCurve (ν i) (q i) := fun i =>
      lawValue_mul (hqi i).1
    simp only [vb, qb, this]
    exact e.symm.sum_comp fun i => revenueCurve (ν i) (q i)
  rw [← hobj]
  refine hc n vb qb hvb0 hqb0 (hsum ▸ hq.2) M fun p hp => ?_
  have hdom : ∀ k, triSale (vb k) (qb k) p ≤ acceptProb (ν (e.symm k)) p := fun k =>
    triSale_le_acceptProb (h0 _) (hreg _) (hqi _) hp
  have hle := priceRev_le_priceRev hp.le hdom fun k => acceptProb_le_one (μ := ν (e.symm k)) p
  refine hle.trans (le_of_eq_of_le ?_ (hM p hp))
  rw [expectedAnonymousRevenue_eq_priceRev]
  simp only [priceRev]
  congr 2
  exact e.symm.prod_comp fun i => 1 - acceptProb (ν i) p

/-- **`∑ R_i (q_i) ≤ ρ M`** with the sharp constant `ρ = 1 + V(Q⁻¹(1))`. -/
theorem sum_revenueCurve_le_alaeiRho_mul (ν : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)]
    (h0 : ∀ i, ν i (Iio 0) = 0) (hreg : ∀ i, IsRegular (ν i)) {M : ℝ}
    (hM : ∀ p, 0 < p → ∫ v, anonymousReceipt p v ∂Measure.pi ν ≤ M)
    {q : ι → ℝ} (hq : IsExAnteFeasible q) :
    ∑ i, revenueCurve (ν i) (q i) ≤ alaeiRho * M :=
  sum_revenueCurve_le_mul ν h0 hreg isTriangularAPBound_alaeiRho hM hq

/-- **`EAR ≤ ρ M`** for arbitrary regular laws on `[0, ∞)`. -/
theorem exAnteRevenue_revenueCurve_le_alaeiRho_mul (ν : ι → Measure ℝ)
    [∀ i, IsProbabilityMeasure (ν i)] (h0 : ∀ i, ν i (Iio 0) = 0) (hreg : ∀ i, IsRegular (ν i))
    {M : ℝ} (hM : ∀ p, 0 < p → ∫ v, anonymousReceipt p v ∂Measure.pi ν ≤ M) :
    exAnteRevenue (fun i => revenueCurve (ν i)) ≤ alaeiRho * M :=
  exAnteRevenue_le fun _ hq => sum_revenueCurve_le_alaeiRho_mul ν h0 hreg hM hq

variable [DecidableEq ι]

/-- **`OPT ≤ ρ · AP` for arbitrary regular laws.** Every mechanism with measurable allocations
in `[0, 1]`, `∑ i, p t i ≤ 1` at every profile, integrable payments, interim rules incentive
compatible on all reports and types in `[0, ∞)` and interim individual rationality at type `0`
earns at most `ρ M`, where `M` bounds the actual expected anonymous-pricing revenue at every
positive price. The IC and IR conditions refer to the Bochner interim rules; reportwise
slice integrability gives their economic interpretation at every report. -/
theorem integral_sum_payment_le_alaeiRho_mul_law (ν : ι → Measure ℝ)
    [∀ i, IsProbabilityMeasure (ν i)] (h0 : ∀ i, ν i (Iio 0) = 0) (hreg : ∀ i, IsRegular (ν i))
    {p x : (ι → ℝ) → ι → ℝ} (hpm : ∀ i, Measurable fun t => p t i)
    (hp : ∀ t i, p t i ∈ Icc (0 : ℝ) 1) (hfeas : ∀ t, ∑ i, p t i ≤ 1)
    (hx : ∀ i, Integrable (fun t => x t i) (Measure.pi ν))
    (hIC : ∀ i b, IsIncentiveCompatibleOn (interimAlloc (Measure.pi ν) p i)
      (interimPayment (Measure.pi ν) x i) 0 b)
    (hIR : ∀ i, 0 ≤ truthfulUtility (interimAlloc (Measure.pi ν) p i)
      (interimPayment (Measure.pi ν) x i) 0)
    {M : ℝ} (hM : ∀ r, 0 < r → ∫ v, anonymousReceipt r v ∂Measure.pi ν ≤ M) :
    ∫ t, ∑ i, x t i ∂(Measure.pi ν) ≤ alaeiRho * M := by
  have hbdd : BddAbove (exAnteValues fun i => revenueCurve (ν i)) := by
    refine ⟨alaeiRho * M, ?_⟩
    rintro _ ⟨q, hq, rfl⟩
    exact sum_revenueCurve_le_alaeiRho_mul ν h0 hreg hM hq
  exact (integral_sum_payment_le_exAnteRevenue_raw ν h0 hpm hp hfeas hx hIC hIR
    (fun i => (hreg i).concaveOn_Icc (h0 i)) hbdd).trans
    (exAnteRevenue_revenueCurve_le_alaeiRho_mul ν h0 hreg hM)

/-- If payments are integrable at every legal report, the interim incentive and participation
conditions compare actual expected payments for all types in `[0, ∞)`. -/
theorem integral_sum_payment_le_alaeiRho_mul_law_of_slices (ν : ι → Measure ℝ)
    [∀ i, IsProbabilityMeasure (ν i)] (h0 : ∀ i, ν i (Iio 0) = 0) (hreg : ∀ i, IsRegular (ν i))
    {p x : (ι → ℝ) → ι → ℝ} (hpm : ∀ i, Measurable fun t => p t i)
    (hp : ∀ t i, p t i ∈ Icc (0 : ℝ) 1) (hfeas : ∀ t, ∑ i, p t i ≤ 1)
    (hx : ∀ i, Integrable (fun t => x t i) (Measure.pi ν))
    (_hxs : MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.HasIntegrableReportSlices
      (Measure.pi ν) x (fun _ => Ici 0))
    (hIC : ∀ i b, IsIncentiveCompatibleOn (interimAlloc (Measure.pi ν) p i)
      (interimPayment (Measure.pi ν) x i) 0 b)
    (hIR : ∀ i, 0 ≤ truthfulUtility (interimAlloc (Measure.pi ν) p i)
      (interimPayment (Measure.pi ν) x i) 0)
    {M : ℝ} (hM : ∀ r, 0 < r → ∫ v, anonymousReceipt r v ∂Measure.pi ν ≤ M) :
    ∫ t, ∑ i, x t i ∂(Measure.pi ν) ≤ alaeiRho * M :=
  integral_sum_payment_le_alaeiRho_mul_law ν h0 hreg hpm hp hfeas hx hIC hIR hM

end MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation
