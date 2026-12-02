/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import PhyslibExt.Chemistry.Amounts.MolarMassComposition

/-!
# Route score of a synthetic route

A step is one setup and cleanup of labware: a one-pot sequence is one step. Its contribution is
weighted time × money spent × material mass. Sum the contributions before dividing by the amount
of target produced. Lower scores are preferred. An intermediate made earlier has zero purchase
price, not zero mass. Yields are reflected in the amounts supplied; unit yield, when assumed, is
an input convention. A physical route has positive hourly rates and target amount, with
nonnegative times, material amounts, prices and molar masses. The real formula is total, but a
failed route has no physical score. The separate manual-only reporting convention takes time cost
to be human time; setting machine time to zero in the general formula need not give that value.

Source: M. Seifrid et al., *Routescore: Punching the Ticket to More Efficient Materials
Development*, ACS Central Science 8 (2022), 122–131, Eqs. 1–3,
[doi:10.1021/acscentsci.1c01002](https://doi.org/10.1021/acscentsci.1c01002).
-/

@[expose] public section

namespace Domains.Chemistry.Cheminformatics.SyntheticRouteScore

/-- The input ledger for a single labware setup. Its real entries have no sign restrictions;
`Step.Physical` records the numerical sign conditions. Only materials in `inputs` enter the sums. -/
structure Step (ι : Type*) where
  /-- Finite set of reactant or reagent entries for this step. -/
  inputs : Finset ι
  /-- Human time spent on the step. -/
  humanTime : ℝ
  /-- Machine time spent on the step. -/
  machineTime : ℝ
  /-- Labour cost per unit of human time. -/
  humanRate : ℝ
  /-- Operating cost per unit of machine time. -/
  machineRate : ℝ
  /-- Molar amount consumed of each material. -/
  amount : ι → ℝ
  /-- Purchase price per unit amount; use zero for material made earlier in the route. -/
  price : ι → ℝ
  /-- Mass per unit amount, including for an intermediate with zero purchase price. -/
  molarMass : ι → ℝ

/-- Form a step ledger from its times, rates, consumed amounts and purchase prices. For each
material, compute its molar mass from the mass and nonzero amount of a separate reference sample.
The amount consumed in the reaction may be zero. The construction imposes no other sign or
accounting conditions. -/
noncomputable def Step.ofReferenceSamples {ι : Type*} (inputs : Finset ι)
    (humanTime machineTime humanRate machineRate : ℝ) (amount price sampleMass sampleAmount : ι → ℝ)
    (hne : ∀ i, sampleAmount i ≠ 0) : Step ι where
  inputs := inputs
  humanTime := humanTime
  machineTime := machineTime
  humanRate := humanRate
  machineRate := machineRate
  amount := amount
  price := price
  molarMass i := _root_.Chemistry.Amounts.molarMass (sampleMass i) (sampleAmount i) (hne i)

/-- Numerical sign conditions: positive hourly rates, nonnegative times, and nonnegative consumed
amount, price and molar mass for every listed input. These conditions alone do not check setup
boundaries or whether a purchase price was already accounted for earlier in the route. -/
structure Step.Physical {ι : Type*} (s : Step ι) : Prop where
  /-- The human hourly rate is strictly positive. -/
  humanRate_pos : 0 < s.humanRate
  /-- The machine hourly rate is strictly positive. -/
  machineRate_pos : 0 < s.machineRate
  /-- Human time is nonnegative. -/
  humanTime_nonneg : 0 ≤ s.humanTime
  /-- Machine time is nonnegative. -/
  machineTime_nonneg : 0 ≤ s.machineTime
  /-- Consumed amounts are nonnegative on the input set. -/
  amount_nonneg : ∀ i ∈ s.inputs, 0 ≤ s.amount i
  /-- Purchase prices are nonnegative on the input set. -/
  price_nonneg : ∀ i ∈ s.inputs, 0 ≤ s.price i
  /-- Molar masses are nonnegative on the input set. -/
  molarMass_nonneg : ∀ i ∈ s.inputs, 0 ≤ s.molarMass i

namespace routeScore

/-- For any real ledger, the Euclidean norm of the two times weighted by reciprocal hourly-rate
ratios. Interpreting the ratios as time weights requires both rates to be positive. -/
noncomputable def timeCost {ι : Type*} (s : Step ι) : ℝ :=
  √(((s.humanRate / s.machineRate) * s.humanTime) ^ 2 +
    ((s.machineRate / s.humanRate) * s.machineTime) ^ 2)

/-- For any real ledger, multiply weighted time by total expenditure and consumed mass.
Physically, zero purchase price removes an input from expenditure but not from mass. -/
noncomputable def stepScore {ι : Type*} (s : Step ι) : ℝ :=
  timeCost s * (s.humanTime * s.humanRate + s.machineTime * s.machineRate +
    ∑ i ∈ s.inputs, s.amount i * s.price i) * ∑ i ∈ s.inputs, s.amount i * s.molarMass i

end routeScore

/-- Sum the step scores and divide by target amount. The physical route score (time × money ×
mass per amount) requires a positive target, the numerical conditions `Step.Physical`, one entry
per labware setup and cleanup (one entry for a one-pot sequence), and zero purchase price for
any intermediate synthesized in an earlier step of the route. Its mass still counts. Without
these conditions this is only a total real-valued expression. -/
noncomputable def routeScore {σ ι : Type*} (steps : Finset σ) (data : σ → Step ι)
    (target : ℝ) : ℝ :=
  (∑ j ∈ steps, routeScore.stepScore (data j)) / target

variable {ι σ : Type*}

/-- Apply `routeScore` to steps whose molar masses come from reference samples. Each sample
amount must be nonzero, but the consumed amount may be zero. No other restrictions are imposed
algebraically; the physical interpretation requires the sign and accounting conditions of
`routeScore` and a positive target. -/
noncomputable def routeScoreOfReferenceSamples (steps : Finset σ) (inputs : σ → Finset ι)
    (humanTime machineTime humanRate machineRate : σ → ℝ)
    (amount price sampleMass sampleAmount : σ → ι → ℝ) (hne : ∀ j i, sampleAmount j i ≠ 0)
    (target : ℝ) : ℝ :=
  routeScore steps (fun j ↦ Step.ofReferenceSamples (inputs j) (humanTime j) (machineTime j)
    (humanRate j) (machineRate j) (amount j) (price j) (sampleMass j) (sampleAmount j) (hne j))
    target

/-- With positive hourly rates, nonnegative human time and zero machine time, the general
formula gives the human time multiplied by the human-to-machine rate ratio. -/
theorem timeCost_machineTime_zero (s : Step ι) (hh : 0 < s.humanRate) (hm : 0 < s.machineRate)
    (ht : 0 ≤ s.humanTime) (hz : s.machineTime = 0) :
    routeScore.timeCost s = (s.humanRate / s.machineRate) * s.humanTime := by
  simp [routeScore.timeCost, hz, Real.sqrt_sq (mul_nonneg (div_nonneg hh.le hm.le) ht)]

/-- When the hourly rates are equal and nonzero, the time cost is the ordinary Euclidean norm
of the two times. This algebraic identity does not require nonnegative times. -/
theorem timeCost_equal_rates (s : Step ι) (hr : s.humanRate = s.machineRate)
    (hn : s.machineRate ≠ 0) :
    routeScore.timeCost s = √(s.humanTime ^ 2 + s.machineTime ^ 2) := by
  simp [routeScore.timeCost, hr, hn]

private theorem expense_nonneg {s : Step ι} (h : s.Physical) :
    0 ≤ s.humanTime * s.humanRate + s.machineTime * s.machineRate +
      ∑ i ∈ s.inputs, s.amount i * s.price i :=
  add_nonneg (add_nonneg (mul_nonneg h.humanTime_nonneg h.humanRate_pos.le)
    (mul_nonneg h.machineTime_nonneg h.machineRate_pos.le))
    (Finset.sum_nonneg fun i hi ↦ mul_nonneg (h.amount_nonneg i hi) (h.price_nonneg i hi))

private theorem mass_nonneg {s : Step ι} (h : s.Physical) :
    0 ≤ ∑ i ∈ s.inputs, s.amount i * s.molarMass i :=
  Finset.sum_nonneg fun i hi ↦ mul_nonneg (h.amount_nonneg i hi) (h.molarMass_nonneg i hi)

private theorem step_nonneg {s : Step ι} (h : s.Physical) : 0 ≤ routeScore.stepScore s :=
  mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (expense_nonneg h)) (mass_nonneg h)

/-- A route with physical steps and positive target amount has nonnegative score,
including the empty route. -/
theorem routeScore_nonneg (steps : Finset σ) (data : σ → Step ι) {target : ℝ}
    (h : ∀ j ∈ steps, (data j).Physical) (ht : 0 < target) : 0 ≤ routeScore steps data target :=
  div_nonneg (Finset.sum_nonneg fun j hj ↦ step_nonneg (h j hj)) ht.le

private theorem time_and_labour_pos {s : Step ι} (h : s.Physical)
    (ht : 0 < s.humanTime ∨ 0 < s.machineTime) :
    0 < routeScore.timeCost s ∧ 0 < s.humanTime * s.humanRate + s.machineTime * s.machineRate := by
  have hr := div_pos h.humanRate_pos h.machineRate_pos
  have mr := div_pos h.machineRate_pos h.humanRate_pos
  rcases ht with ht | ht
  · exact ⟨Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (sq_pos_of_pos (mul_pos hr ht))
      (sq_nonneg _)), add_pos_of_pos_of_nonneg (mul_pos ht h.humanRate_pos)
      (mul_nonneg h.machineTime_nonneg h.machineRate_pos.le)⟩
  · exact ⟨Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg _)
      (sq_pos_of_pos (mul_pos mr ht))), add_pos_of_nonneg_of_pos
      (mul_nonneg h.humanTime_nonneg h.humanRate_pos.le) (mul_pos ht h.machineRate_pos)⟩

private theorem step_pos_iff {s : Step ι} (h : s.Physical) :
    0 < routeScore.stepScore s ↔ (0 < s.humanTime ∨ 0 < s.machineTime) ∧
      ∃ i ∈ s.inputs, 0 < s.amount i ∧ 0 < s.molarMass i := by
  have hm := Finset.sum_pos_iff_of_nonneg fun i hi ↦
    mul_nonneg (h.amount_nonneg i hi) (h.molarMass_nonneg i hi)
  constructor
  · intro hp
    have hmass := pos_of_mul_pos_right hp (mul_nonneg (Real.sqrt_nonneg _) (expense_nonneg h))
    obtain ⟨i, hi, hp'⟩ := hm.mp hmass
    refine ⟨?_, i, hi, pos_of_mul_pos_left hp' (h.molarMass_nonneg i hi),
      pos_of_mul_pos_right hp' (h.amount_nonneg i hi)⟩
    by_cases hh : 0 < s.humanTime
    · exact Or.inl hh
    · right
      by_contra! hm'
      have hz := (le_of_not_gt hh).antisymm h.humanTime_nonneg
      simp [routeScore.stepScore, routeScore.timeCost, hz, hm'.antisymm h.machineTime_nonneg] at hp
  · rintro ⟨ht, i, hi, ha, hw⟩
    obtain ⟨htt, hl⟩ := time_and_labour_pos h ht
    exact mul_pos (mul_pos htt (add_pos_of_pos_of_nonneg hl (Finset.sum_nonneg fun k hk ↦
      mul_nonneg (h.amount_nonneg k hk) (h.price_nonneg k hk)))) (hm.mpr ⟨i, hi, mul_pos ha hw⟩)

/-- For physical steps and positive target, the score is positive exactly when some single
step uses human or machine time and consumes a positive amount of a positive-molar-mass input.
The input need not have positive purchase price. -/
theorem routeScore_pos_iff (steps : Finset σ) (data : σ → Step ι) {target : ℝ}
    (h : ∀ j ∈ steps, (data j).Physical) (ht : 0 < target) :
    0 < routeScore steps data target ↔ ∃ j ∈ steps,
      (0 < (data j).humanTime ∨ 0 < (data j).machineTime) ∧
        ∃ i ∈ (data j).inputs, 0 < (data j).amount i ∧ 0 < (data j).molarMass i := by
  rw [routeScore, div_pos_iff_of_pos_right ht, Finset.sum_pos_iff_of_nonneg
    (fun j hj ↦ step_nonneg (h j hj))]
  exact exists_congr fun j ↦ and_congr_right fun hj ↦ step_pos_iff (h j hj)

/-- Increasing a positive target amount while keeping every physical step fixed can only
lower the score (and leaves a zero score unchanged). -/
theorem routeScore_antitone_target (steps : Finset σ) (data : σ → Step ι) {a b : ℝ}
    (h : ∀ j ∈ steps, (data j).Physical) (ha : 0 < a) (hab : a ≤ b) :
    routeScore steps data b ≤ routeScore steps data a :=
  div_le_div_of_nonneg_left (Finset.sum_nonneg fun j hj ↦ step_nonneg (h j hj)) ha hab

/-- For any real data and the same real denominator, disjoint sets of steps contribute
additively. This partitions the set of setups, not the operations inside one setup. -/
theorem routeScore_union [DecidableEq σ] {a b : Finset σ} (hab : Disjoint a b)
    (data : σ → Step ι) (target : ℝ) : routeScore (a ∪ b) data target =
      routeScore a data target + routeScore b data target := by
  simp only [routeScore, Finset.sum_union hab, add_div]

/-- Pooling disjoint batches of positive outputs `x` and `y` gives the output-weighted
average of their scores, with weights `x / (x + y)` and `y / (x + y)`. No sign assumptions on
step data are needed for this identity. -/
theorem routeScore_pool [DecidableEq σ] {a b : Finset σ} (hab : Disjoint a b)
    (data : σ → Step ι) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    routeScore (a ∪ b) data (x + y) =
      x / (x + y) * routeScore a data x + y / (x + y) * routeScore b data y := by
  rw [routeScore_union hab]
  unfold routeScore
  congr 1 <;> field_simp

/-- Repeating each setup once in every batch of a nonempty finite batch set and multiplying
the target by the batch count preserves the score. This is replication of whole steps, not
enlargement of each step. Algebraically, the identity holds for all real ledgers and targets. -/
theorem routeScore_replicate {β : Type*} (batches : Finset β) (hb : batches.Nonempty)
    (steps : Finset σ) (data : σ → Step ι) (target : ℝ) :
    routeScore (batches ×ˢ steps) (fun j ↦ data j.2) (batches.card * target) =
      routeScore steps data target := by
  simp only [routeScore, Finset.sum_product, Finset.sum_const, nsmul_eq_mul]
  exact mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr hb.card_ne_zero)

private theorem weighted_sum_le {s : Finset ι} {x y w v : ι → ℝ}
    (hx : ∀ i ∈ s, 0 ≤ x i) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hxy : ∀ i ∈ s, x i ≤ y i) (hwv : ∀ i ∈ s, w i ≤ v i) :
    ∑ i ∈ s, x i * w i ≤ ∑ i ∈ s, y i * v i :=
  Finset.sum_le_sum fun i hi ↦ mul_le_mul (hxy i hi) (hwv i hi) (hw i hi)
    ((hx i hi).trans (hxy i hi))

private theorem timeCost_le {s t : Step ι} (h : s.Physical)
    (hr : s.humanRate = t.humanRate) (mr : s.machineRate = t.machineRate)
    (ht : s.humanTime ≤ t.humanTime) (mt : s.machineTime ≤ t.machineTime) :
    routeScore.timeCost s ≤ routeScore.timeCost t := by
  unfold routeScore.timeCost
  rw [← hr, ← mr]
  have hh := div_nonneg h.humanRate_pos.le h.machineRate_pos.le
  have hm := div_nonneg h.machineRate_pos.le h.humanRate_pos.le
  apply Real.sqrt_le_sqrt
  exact add_le_add
    ((sq_le_sq₀ (mul_nonneg hh h.humanTime_nonneg) (mul_nonneg hh (h.humanTime_nonneg.trans ht))).2
      (mul_le_mul_of_nonneg_left ht hh))
    ((sq_le_sq₀ (mul_nonneg hm h.machineTime_nonneg)
      (mul_nonneg hm (h.machineTime_nonneg.trans mt))).2 (mul_le_mul_of_nonneg_left mt hm))

private theorem stepScore_le {s t : Step ι} (h : s.Physical) (hi : s.inputs = t.inputs)
    (hr : s.humanRate = t.humanRate) (mr : s.machineRate = t.machineRate)
    (ht : s.humanTime ≤ t.humanTime) (mt : s.machineTime ≤ t.machineTime)
    (ha : ∀ i ∈ s.inputs, s.amount i ≤ t.amount i) (hp : ∀ i ∈ s.inputs, s.price i ≤ t.price i)
    (hw : ∀ i ∈ s.inputs, s.molarMass i ≤ t.molarMass i) :
    routeScore.stepScore s ≤ routeScore.stepScore t := by
  have htt := timeCost_le h hr mr ht mt
  have hc := weighted_sum_le h.amount_nonneg h.price_nonneg ha hp
  have hm := weighted_sum_le h.amount_nonneg h.molarMass_nonneg ha hw
  have he := add_le_add (add_le_add (mul_le_mul_of_nonneg_right ht h.humanRate_pos.le)
    (mul_le_mul_of_nonneg_right mt h.machineRate_pos.le)) hc
  unfold routeScore.stepScore
  rw [← hi, ← hr, ← mr]
  exact mul_le_mul (mul_le_mul htt he (expense_nonneg h) (Real.sqrt_nonneg _)) hm
    (mass_nonneg h) (mul_nonneg (Real.sqrt_nonneg _) ((expense_nonneg h).trans he))

/-- At a common positive target, a physical route is no worse than one with the same setups,
hourly rates and input sets but weakly larger human and machine times, amounts, purchase prices
and molar masses in every step. The hourly rates themselves enter reciprocal ratios and are not
independent monotone weights. -/
theorem routeScore_mono (steps : Finset σ) (a b : σ → Step ι) {target : ℝ} (ht : 0 < target)
    (h : ∀ j ∈ steps, (a j).Physical)
    (hle : ∀ j ∈ steps, (a j).inputs = (b j).inputs ∧
      (a j).humanRate = (b j).humanRate ∧ (a j).machineRate = (b j).machineRate ∧
      (a j).humanTime ≤ (b j).humanTime ∧ (a j).machineTime ≤ (b j).machineTime ∧
      ∀ i ∈ (a j).inputs, (a j).amount i ≤ (b j).amount i ∧ (a j).price i ≤ (b j).price i ∧
        (a j).molarMass i ≤ (b j).molarMass i) :
    routeScore steps a target ≤ routeScore steps b target := by
  apply (div_le_div_iff_of_pos_right ht).2
  apply Finset.sum_le_sum
  intro j hj
  obtain ⟨hi, hr, mr, th, tm, hm⟩ := hle j hj
  exact stepScore_le (h j hj) hi hr mr th tm (fun i hi ↦ (hm i hi).1)
    (fun i hi ↦ (hm i hi).2.1) (fun i hi ↦ (hm i hi).2.2)

private theorem sum_scale_products (a : Finset ι) (f g : ι → ℝ) (x y : ℝ) :
    (∑ i ∈ a, x * f i * (y * g i)) = (x * y) * ∑ i ∈ a, f i * g i := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

private theorem timeCost_scale {s : Step ι} {k r : ℝ} (hk : 0 ≤ k) (hr : r ≠ 0) :
    routeScore.timeCost { s with
      humanTime := k * s.humanTime
      machineTime := k * s.machineTime
      humanRate := r * s.humanRate
      machineRate := r * s.machineRate } = k * routeScore.timeCost s := by
  simp only [routeScore.timeCost, mul_div_mul_left _ _ hr]
  calc
    _ = √(k ^ 2 * (((s.humanRate / s.machineRate) * s.humanTime) ^ 2 +
        ((s.machineRate / s.humanRate) * s.machineTime) ^ 2)) := by
      congr 1
      ring
    _ = _ := by rw [Real.sqrt_mul (sq_nonneg k), Real.sqrt_sq hk]

private theorem stepScore_scale {s : Step ι} {k : ℝ} (hk : 0 ≤ k) :
    routeScore.stepScore { s with
      humanTime := k * s.humanTime
      machineTime := k * s.machineTime
      amount := fun i ↦ k * s.amount i } = k ^ 3 * routeScore.stepScore s := by
  have ht := timeCost_scale (s := s) hk one_ne_zero
  simp only [one_mul] at ht
  unfold routeScore.stepScore
  calc
    _ = (k * routeScore.timeCost s) * _ * _ := congrArg (fun t ↦ t * _ * _) ht
    _ = _ := by
      simp only [mul_assoc, ← Finset.mul_sum]
      ring

/-- At fixed hourly rates, prices and molar masses, multiplying both times and all input
amounts in every step, and the target, by `k > 0` multiplies the score by `k²`. The three
numerator factors each scale by `k`; the denominator scales only once. No other sign hypotheses
are required for the identity. -/
theorem routeScore_scale (steps : Finset σ) (data : σ → Step ι) (target : ℝ) {k : ℝ}
    (hk : 0 < k) :
    routeScore steps (fun j ↦ { data j with
      humanTime := k * (data j).humanTime
      machineTime := k * (data j).machineTime
      amount := fun i ↦ k * (data j).amount i }) (k * target) =
      k ^ 2 * routeScore steps data target := by
  simp only [routeScore, stepScore_scale hk.le, ← Finset.mul_sum]
  rw [pow_succ k 2, mul_assoc, mul_div_assoc, mul_div_mul_left _ _ hk.ne']

private theorem stepScore_units {s : Step ι} {τ d q : ℝ} (m : ℝ)
    (ht : 0 < τ) (hd : 0 < d) (hq : q ≠ 0) :
    routeScore.stepScore { s with
      humanTime := τ * s.humanTime
      machineTime := τ * s.machineTime
      humanRate := (d / τ) * s.humanRate
      machineRate := (d / τ) * s.machineRate
      amount := fun i ↦ q * s.amount i
      price := fun i ↦ (d / q) * s.price i
      molarMass := fun i ↦ (m / q) * s.molarMass i } = (τ * d * m) * routeScore.stepScore s := by
  have htt := timeCost_scale (s := s) ht.le (div_pos hd ht).ne'
  have hτ : τ * (d / τ) = d := by field_simp
  have hdq : q * (d / q) = d := by field_simp
  have hmq : q * (m / q) = m := by field_simp
  simp only [routeScore.stepScore, sum_scale_products, hdq, hmq]
  calc
    _ = (τ * routeScore.timeCost s) * _ * _ := congrArg (fun t ↦ t * _ * _) htt
    _ = _ := by
      rw [mul_mul_mul_comm τ _ (d / τ), mul_mul_mul_comm τ _ (d / τ), hτ]
      ring

/-- Convert numerical time, money, mass and amount by factors `τ`, `d`, `m`, `q`.
Hourly rates then convert by `d/τ`, prices by `d/q`, molar masses by `m/q`, and target by `q`.
The score converts by `τ*d*m/q`: its unit is time × money × mass per amount. The identity
assumes positive `τ`, `d`, `q` but allows any real entries and `m`; a mass-unit conversion has
`m > 0`. -/
theorem routeScore_convert_units (steps : Finset σ) (data : σ → Step ι) (target : ℝ)
    (m : ℝ) {τ d q : ℝ} (ht : 0 < τ) (hd : 0 < d) (hq : 0 < q) :
    routeScore steps (fun j ↦ { data j with
      humanTime := τ * (data j).humanTime
      machineTime := τ * (data j).machineTime
      humanRate := (d / τ) * (data j).humanRate
      machineRate := (d / τ) * (data j).machineRate
      amount := fun i ↦ q * (data j).amount i
      price := fun i ↦ (d / q) * (data j).price i
      molarMass := fun i ↦ (m / q) * (data j).molarMass i }) (q * target) =
      (τ * d * m / q) * routeScore steps data target := by
  simp only [routeScore, stepScore_units m ht hd hq.ne', ← Finset.mul_sum]
  ring_nf

end Domains.Chemistry.Cheminformatics.SyntheticRouteScore
