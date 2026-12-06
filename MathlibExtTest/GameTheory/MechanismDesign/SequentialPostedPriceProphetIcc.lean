/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.SequentialPostedPriceProphetIcc
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open MeasureTheory Set Function
open MathlibExt.GameTheory.MechanismDesign
open MathlibExt.GameTheory.MechanismDesign.SingleParameter
open MathlibExt.GameTheory.MechanismDesign.UnitDemandPricing
open MathlibExt.GameTheory.MechanismDesign.SingleItemPricing

namespace MathlibExtTest.GameTheory.MechanismDesign.SequentialPostedPriceProphetIcc

/-! ## Uniform laws on `[aᵢ, bᵢ]` -/

/-- Uniform densities `1 / (bᵢ - aᵢ)`. -/
private noncomputable def fU (a b : Fin 2 → ℝ) : Fin 2 → ℝ → ℝ := fun i _ => 1 / (b i - a i)

private theorem fU_cont (a b : Fin 2 → ℝ) : ∀ i, ContinuousOn (fU a b i) (Icc (a i) (b i)) :=
  fun _ => continuousOn_const

private theorem fU_pos {a b : Fin 2 → ℝ} (hab : ∀ i, a i < b i) :
    ∀ i, ∀ t ∈ Icc (a i) (b i), 0 < fU a b i t :=
  fun i _ _ => one_div_pos.2 (sub_pos.2 (hab i))

private theorem fU_one {a b : Fin 2 → ℝ} (hab : ∀ i, a i < b i) :
    ∀ i, ∫ t in a i..b i, fU a b i t = 1 := by
  intro i
  simp only [fU, intervalIntegral.integral_const, smul_eq_mul]
  field_simp [(sub_pos.2 (hab i)).ne']

/-- The virtual value of the uniform law on `[aᵢ, bᵢ]` is `2 t - bᵢ`. -/
private theorem virtualValue_fU {a b : Fin 2 → ℝ} (hab : ∀ i, a i < b i) (i : Fin 2) (t : ℝ) :
    virtualValue (fU a b i) (a i) (b i) (fU_one hab i) t = 2 * t - b i := by
  unfold virtualValue
  simp only [fU, intervalIntegral.integral_const, smul_eq_mul]
  field_simp [(sub_pos.2 (hab i)).ne']
  ring

private theorem fU_reg {a b : Fin 2 → ℝ} (hab : ∀ i, a i < b i) :
    ∀ i, MonotoneOn (virtualValue (fU a b i) (a i) (b i) (fU_one hab i)) (Icc (a i) (b i)) := by
  intro i x _ y _ hxy
  rw [virtualValue_fU hab, virtualValue_fU hab]
  linarith

private theorem hRU {a b : Fin 2 → ℝ} (hab : ∀ i, a i < b i) :
    RegularValues (fU a b) a b :=
  RegularValues.of_continuousOn hab (fU_cont a b) (fU_pos hab) (fU_one hab) (fU_reg hab)

private theorem virtual_hRU {a b : Fin 2 → ℝ} (hab : ∀ i, a i < b i) (i : Fin 2) (t : ℝ) :
    (hRU hab).virtual i t = 2 * t - b i :=
  virtualValue_fU hab i t

/-- **Reserve prices of the uniform law.** Below `bᵢ` the cutoff `τ` is realized by the price
`max aᵢ ((τ + bᵢ) / 2)`: the lower endpoint when `τ ≤ φᵢ(aᵢ) = 2aᵢ - bᵢ`, otherwise the value
where `φᵢ` crosses `τ`. -/
private theorem reservePrice_hRU {a b : Fin 2 → ℝ} (hab : ∀ i, a i < b i) (i : Fin 2) {τ : ℝ}
    (hτ : τ < b i) : (hRU hab).reservePrice i τ = max (a i) ((τ + b i) / 2) := by
  rcases le_or_gt τ (2 * a i - b i) with hle | hlt
  · rw [max_eq_left (by linarith)]
    refine (hRU hab).reservePrice_eq_left i fun t ht => ?_
    rw [virtual_hRU hab]
    linarith [ht.1]
  · rw [max_eq_right (by linarith)]
    have hmem : (τ + b i) / 2 ∈ Ioo (a i) (b i) := ⟨by linarith, by linarith⟩
    refine le_antisymm ((hRU hab).reservePrice_le_of_mem i hmem ?_)
      ((hRU hab).le_reservePrice_of_forall i (fun t _ ht => ?_) (by linarith))
    · rw [virtual_hRU hab]
      linarith
    · rw [virtual_hRU hab] at ht
      linarith

/-- **Cutoffs at or above the top.** At `τ ≥ bᵢ` no interior value reaches `τ` and the price is
`τ`: for `τ > bᵢ` no value in the support buys, and for `τ = bᵢ = φᵢ(bᵢ)` only the endpoint value
`bᵢ` (a null event) buys, at indifference. -/
private theorem reservePrice_hRU_of_le {a b : Fin 2 → ℝ} (hab : ∀ i, a i < b i) (i : Fin 2)
    {τ : ℝ} (hτ : b i ≤ τ) : (hRU hab).reservePrice i τ = τ := by
  rw [(hRU hab).reservePrice_eq_max i fun t ht => by rw [virtual_hRU hab]; linarith [ht.2],
    max_eq_left hτ]

/-! ## A heterogeneous law with positive lower endpoints: `[2, 3]` and `[1/2, 2]` -/

private noncomputable def aA : Fin 2 → ℝ := ![2, 1 / 2]
private def bA : Fin 2 → ℝ := ![3, 2]

private theorem habA : ∀ i, aA i < bA i := by
  intro i; fin_cases i <;> norm_num [aA, bA]

private theorem haA : ∀ i, 0 ≤ aA i := by
  intro i; fin_cases i <;> norm_num [aA]

-- The virtual values: `φ₀(t) = 2t - 3` with `φ₀(2) = 1 > 0`, and `φ₁(t) = 2t - 2` with
-- `φ₁(1/2) = -1 < 0`.
example : (hRU habA).virtual 0 (aA 0) = 1 ∧ (hRU habA).virtual 1 (aA 1) = -1 := by
  refine ⟨?_, ?_⟩ <;> rw [virtual_hRU habA] <;> norm_num [aA, bA]

/-! ### The theorem at this law, in both orders -/

-- **Half of every admissible mechanism's revenue**, in original units, in every order.
example (σ : Equiv.Perm (Fin 2)) {p x : (Fin 2 → ℝ) → Fin 2 → ℝ}
    (hadm : SingleItemOptimalAuction.IsFeasibleBICIRIcc (fU aA bA) aA bA p x) :
    (∫ t, ∑ i, x t i ∂(Measure.pi (valueLaw (fU aA bA) aA bA))) / 2 ≤
      sequentialPostedPriceRevenue (valueLaw (fU aA bA) aA bA) σ (prophetPriceIcc (hRU habA)) :=
  half_integral_sum_pay_le_sequentialPostedPriceRevenue_Icc haA habA (fU_cont aA bA) (fU_pos habA)
    (fU_one habA) (fU_reg habA) σ hadm

-- Half of the optimal revenue in both orders: against the optimal auction itself in the
-- identity order, and through the optimal-revenue form in the reversed order.
example :
    (∫ t, ∑ i, SingleItemOptimalAuction.optimalPayIcc (fU aA bA) aA bA (fU_one habA) t i
        ∂(Measure.pi (valueLaw (fU aA bA) aA bA))) / 2 ≤
      sequentialPostedPriceRevenue (valueLaw (fU aA bA) aA bA) 1 (prophetPriceIcc (hRU habA)) ∧
    (∫ t, ∑ i, SingleItemOptimalAuction.optimalPayIcc (fU aA bA) aA bA (fU_one habA) t i
        ∂(Measure.pi (valueLaw (fU aA bA) aA bA))) / 2 ≤
      sequentialPostedPriceRevenue (valueLaw (fU aA bA) aA bA) (Equiv.swap 0 1)
        (prophetPriceIcc (hRU habA)) :=
  ⟨half_integral_sum_pay_le_sequentialPostedPriceRevenue_Icc haA habA (fU_cont aA bA)
      (fU_pos habA) (fU_one habA) (fU_reg habA) 1
      (SingleItemOptimalAuction.isFeasibleBICIRIcc_optimalIcc haA habA (fU_cont aA bA)
        (fU_pos habA) (fU_reg habA)),
    half_integral_sum_optimalPayIcc_le_sequentialPostedPriceRevenue haA habA (fU_cont aA bA)
      (fU_pos habA) (fU_one habA) (fU_reg habA) _⟩

-- The existence form: in each order, prices at least the lower endpoints, an admissible DSIC,
-- individually rational and normalized mechanism with no lowest-type rent, and the factor half.
example (σ : Equiv.Perm (Fin 2)) :
    ∃ q : Fin 2 → ℝ, (∀ i, aA i ≤ q i) ∧
      SingleItemOptimalAuction.IsFeasibleBICIRIcc (fU aA bA) aA bA
        (sequentialPostedPrice σ q).alloc (sequentialPostedPrice σ q).pay ∧
      (sequentialPostedPrice σ q).IsDSIC ∧ (sequentialPostedPrice σ q).IsIndividuallyRational ∧
      (sequentialPostedPrice σ q).IsNormalized ∧
      (∀ i, truthfulUtility
        (interimAlloc (Measure.pi (valueLaw (fU aA bA) aA bA)) (sequentialPostedPrice σ q).alloc i)
        (interimPayment (Measure.pi (valueLaw (fU aA bA) aA bA)) (sequentialPostedPrice σ q).pay i)
        (aA i) = 0) ∧
      ∀ p x : (Fin 2 → ℝ) → Fin 2 → ℝ,
        SingleItemOptimalAuction.IsFeasibleBICIRIcc (fU aA bA) aA bA p x →
        (∫ t, ∑ i, x t i ∂(Measure.pi (valueLaw (fU aA bA) aA bA))) / 2 ≤
          sequentialPostedPriceRevenue (valueLaw (fU aA bA) aA bA) σ q :=
  exists_sequentialPostedPrice_half_optimalRevenue_Icc haA habA (fU_cont aA bA) (fU_pos habA)
    (fU_one habA) (fU_reg habA) σ

/-! ### The prophet cutoff of this law and its prices -/

/-- Every virtual prize at this law is at most `3`. -/
private theorem virtualPrizeIcc_A_le (i : Fin 2) (t : Fin 2 → ℝ) :
    virtualPrizeIcc (fU aA bA) aA bA (fU_one habA) i t ≤ 3 := by
  have hb : bA i ≤ 3 := by fin_cases i <;> norm_num [bA]
  have hc : max (aA i) (min (bA i) (t i)) ≤ bA i :=
    max_le (habA i).le (min_le_left _ _)
  unfold virtualPrizeIcc SingleItemOptimalAuction.scoreIcc
  split_ifs
  · exact max_le ((min_le_left _ _).trans (by norm_num)) (by norm_num)
  · rw [virtualValue_fU habA]
    exact max_le (by linarith) (by norm_num)

/-- The prophet cutoff of this law, half of the optimal revenue, lies in `[0, 3/2]`, below both
upper endpoints. -/
private theorem prophetCutoff_A_mem :
    (∫ t, ∑ j, SingleItemOptimalAuction.optimalPayIcc (fU aA bA) aA bA (fU_one habA) t j
      ∂(Measure.pi (valueLaw (fU aA bA) aA bA))) / 2 ∈ Icc (0 : ℝ) (3 / 2) := by
  have : ∀ j, IsProbabilityMeasure (valueLaw (fU aA bA) aA bA j) := fun j =>
    (hRU habA).isProbabilityMeasure j
  rw [integral_sum_optimalPayIcc_eq_integral_sup' haA habA (fU_cont aA bA) (fU_pos habA)
    (fU_one habA) (fU_reg habA)]
  have hnn : ∀ t, 0 ≤ Finset.univ.sup' Finset.univ_nonempty
      (fun i => virtualPrizeIcc (fU aA bA) aA bA (fU_one habA) i t) := fun t =>
    (le_max_right _ _).trans (Finset.le_sup'
      (fun i => virtualPrizeIcc (fU aA bA) aA bA (fU_one habA) i t) (Finset.mem_univ 0))
  have h0 : 0 ≤ ∫ t, Finset.univ.sup' Finset.univ_nonempty
      (fun i => virtualPrizeIcc (fU aA bA) aA bA (fU_one habA) i t)
      ∂(Measure.pi (valueLaw (fU aA bA) aA bA)) :=
    integral_nonneg hnn
  have h3 := norm_integral_le_of_norm_le_const (μ := Measure.pi (valueLaw (fU aA bA) aA bA))
    (f := fun t => Finset.univ.sup' Finset.univ_nonempty
      (fun i => virtualPrizeIcc (fU aA bA) aA bA (fU_one habA) i t))
    (C := 3) (ae_of_all _ fun t => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hnn t)]
      exact Finset.sup'_le _ _ fun i _ => virtualPrizeIcc_A_le i t)
  rw [Real.norm_eq_abs, abs_of_nonneg h0, probReal_univ, mul_one] at h3
  exact ⟨by linarith, by linarith⟩

-- **The prophet prices of this law are realized cutoffs**: bidder `i` is offered
-- `max aᵢ ((τ + bᵢ) / 2)` at the prophet cutoff `τ = OPT/2 ∈ [0, 3/2]`, so no bidder is
-- skipped; bidder 0 is offered its lower endpoint `2` exactly when `τ ≤ φ₀(2) = 1`.
example (i : Fin 2) : prophetPriceIcc (hRU habA) i =
    max (aA i) (((∫ t, ∑ j, SingleItemOptimalAuction.optimalPayIcc (fU aA bA) aA bA
      (fU_one habA) t j ∂(Measure.pi (valueLaw (fU aA bA) aA bA))) / 2 + bA i) / 2) := by
  have hτ := prophetCutoff_A_mem
  have hb : 3 / 2 < bA i := by fin_cases i <;> norm_num [bA]
  exact reservePrice_hRU habA i (by linarith [hτ.2])

/-! ### Prices at chosen cutoffs: `pᵢ = aᵢ`, interior prices and unreachable cutoffs -/

-- Below `φ₀(a₀) = 1` bidder 0 is offered its lower endpoint, and also at `τ = φ₀(a₀)`.
example : (hRU habA).reservePrice 0 (1 / 2) = aA 0 ∧ (hRU habA).reservePrice 0 1 = aA 0 := by
  refine ⟨?_, ?_⟩ <;> rw [reservePrice_hRU habA 0 (by norm_num [bA])] <;> norm_num [aA, bA]

-- At `τ = 1/2`, between `φ₁(a₁) = -1` and `b₁ = 2`, bidder 1 gets the interior price `5/4`; the
-- price is `(τ + 2) / 2` for `-1 ≤ τ ≤ 2`, an interior point exactly when `-1 < τ < 2`.
example : (hRU habA).reservePrice 1 (1 / 2) = 5 / 4 := by
  rw [reservePrice_hRU habA 1 (by norm_num [bA])]; norm_num [aA, bA]

-- At `τ = 5/2 > b₁ = 2` the cutoff is unreachable for bidder 1: its price `5/2` exceeds every
-- value in its support, so it never buys there.
example (σ : Equiv.Perm (Fin 2)) (t : Fin 2 → ℝ) (ht : t 1 ∈ Icc (aA 1) (bA 1)) :
    (sequentialPostedPrice σ fun i => (hRU habA).reservePrice i (5 / 2)).alloc t 1 = 0 := by
  refine sequentialPostedPrice_alloc_of_not_isFirstAcceptor (b := t) (i := 1) fun hacc => ?_
  have h1 := hacc.1
  dsimp only at h1
  rw [reservePrice_hRU_of_le habA 1 (by norm_num [bA])] at h1
  have : t 1 ≤ 2 := by
    have h2 := ht.2
    simp only [bA, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h2
    exact h2
  linarith

-- At `τ = b₁ = 2 = φ₁(2)` the price is `2`: the endpoint value `2` qualifies and buys at
-- indifference when bidder 0 (price `5/2` at this cutoff) declines.
example : (hRU habA).virtual 1 (bA 1) = 2 ∧
    (sequentialPostedPrice 1 fun i => (hRU habA).reservePrice i 2).pay ![2, 2] 1 = 2 := by
  have hp1 : (hRU habA).reservePrice 1 2 = 2 :=
    reservePrice_hRU_of_le habA 1 (by norm_num [bA])
  have hp0 : (hRU habA).reservePrice 0 2 = 5 / 2 := by
    rw [reservePrice_hRU habA 0 (by norm_num [bA])]; norm_num [aA, bA]
  refine ⟨by rw [virtual_hRU habA]; norm_num [bA], ?_⟩
  have hacc : IsFirstAcceptor 1 (fun i => (hRU habA).reservePrice i 2) ![2, 2] 1 := by
    refine (isFirstAcceptor_one_iff _ _ _).2 ⟨by simp only [hp1, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, le_refl], fun j hj => ?_⟩
    have hj0 : j = 0 := by omega
    subst hj0
    simp only [hp0, Matrix.cons_val_zero]
    norm_num
  rw [sequentialPostedPrice_pay_of_isFirstAcceptor (b := ![2, 2]) (i := 1) hacc, hp1]

-- At `τ = b₁ = 2` every value of bidder 1 below the endpoint declines, in every order: only the
-- endpoint value `2`, a null event, qualifies.
example (σ : Equiv.Perm (Fin 2)) (t : Fin 2 → ℝ) (ht : t 1 < bA 1) :
    (sequentialPostedPrice σ fun i => (hRU habA).reservePrice i 2).alloc t 1 = 0 := by
  refine sequentialPostedPrice_alloc_of_not_isFirstAcceptor (b := t) (i := 1) fun hacc => ?_
  have h1 := hacc.1
  dsimp only at h1
  rw [reservePrice_hRU_of_le habA 1 (by norm_num [bA])] at h1
  have : t 1 < 2 := by
    simp only [bA, Matrix.cons_val_one, Matrix.cons_val_fin_one] at ht
    exact ht
  linarith

/-! ### The lowest type: no rent, and a purchase at `p₀ = a₀` -/

-- With every price at least the lower endpoint, each lowest type gets zero interim utility.
example (σ : Equiv.Perm (Fin 2)) (τ : ℝ) (i : Fin 2) :
    truthfulUtility
      (interimAlloc (Measure.pi (valueLaw (fU aA bA) aA bA))
        (sequentialPostedPrice σ fun j => (hRU habA).reservePrice j τ).alloc i)
      (interimPayment (Measure.pi (valueLaw (fU aA bA) aA bA))
        (sequentialPostedPrice σ fun j => (hRU habA).reservePrice j τ).pay i) (aA i) = 0 :=
  sequentialPostedPrice_truthfulUtility_left σ (fun j => (hRU habA).left_le_reservePrice j τ) _ i

-- At `τ = 1/2` bidder 0's lowest type `2`, offered first, buys at indifference and pays `2`.
example :
    (sequentialPostedPrice 1 fun i => (hRU habA).reservePrice i (1 / 2)).pay ![2, 1] 0 = 2 := by
  have hp0 : (hRU habA).reservePrice 0 (1 / 2) = 2 := by
    rw [reservePrice_hRU habA 0 (by norm_num [bA])]; norm_num [aA, bA]
  have hacc : IsFirstAcceptor 1 (fun i => (hRU habA).reservePrice i (1 / 2)) ![2, 1] 0 :=
    (isFirstAcceptor_one_iff _ _ _).2 ⟨by simp only [hp0, Matrix.cons_val_zero, le_refl],
      fun j hj => absurd hj (Fin.not_lt_zero j)⟩
  rw [sequentialPostedPrice_pay_of_isFirstAcceptor (b := ![2, 1]) (i := 0) hacc, hp0]

-- Ties at the price have probability zero: value laws have no atoms.
example (i : Fin 2) (p : ℝ) : valueLaw (fU aA bA) aA bA i {p} = 0 :=
  RegularValues.valueLaw_singleton i p

/-! ### Revenue is virtual surplus at this law -/

example (σ : Equiv.Perm (Fin 2)) (τ : ℝ) :
    sequentialPostedPriceRevenue (valueLaw (fU aA bA) aA bA) σ
        (fun i => (hRU habA).reservePrice i τ) =
      ∫ t, ∑ i, virtualValue (fU aA bA i) (aA i) (bA i) (fU_one habA i) (t i) *
        (sequentialPostedPrice σ fun i => (hRU habA).reservePrice i τ).alloc t i
        ∂(Measure.pi (valueLaw (fU aA bA) aA bA)) :=
  sequentialPostedPriceRevenue_eq_integral_virtualValue_Icc haA habA (fU_cont aA bA)
    (fU_pos habA) (fU_one habA) σ fun i => (hRU habA).left_le_reservePrice i τ

/-! ### Original units: every buyer of bidder 0 pays at least `a₀ = 2` -/

/-- Posting `2` to bidder 0 first sells with probability one at this law, because its value lies
in `[2, 3]`; the expected actual payments are exactly `a₀ = 2`. -/
private theorem revenue_two_A :
    sequentialPostedPriceRevenue (valueLaw (fU aA bA) aA bA) 1 ![2, 2] = 2 := by
  have : ∀ j, IsProbabilityMeasure (valueLaw (fU aA bA) aA bA j) := (hRU habA).isProbabilityMeasure
  have hae := ae_forall_mem_Ioo_valueLaw habA (fU_cont aA bA) (fU_pos habA) (fU_one habA)
  unfold sequentialPostedPriceRevenue
  rw [integral_congr_ae (g := fun _ => (2 : ℝ)) ?_, integral_const, probReal_univ, one_smul]
  filter_upwards [hae] with t ht
  have h0 : (2 : ℝ) ≤ t 0 := by
    have := (ht 0).1
    norm_num [aA] at this
    linarith
  have hacc : IsFirstAcceptor 1 ![2, 2] t 0 :=
    (isFirstAcceptor_one_iff _ _ _).2
      ⟨by simpa using h0, fun j hj => absurd hj (Fin.not_lt_zero j)⟩
  have hnot : ¬ IsFirstAcceptor 1 ![2, 2] t 1 := fun h => by
    have := ((isFirstAcceptor_one_iff _ _ _).1 h).2 0 (by decide)
    simp only [Matrix.cons_val_zero] at this
    linarith
  rw [Fin.sum_univ_two, sequentialPostedPrice_pay_of_isFirstAcceptor (b := t) (i := 0) hacc,
    sequentialPostedPrice_pay_of_not_isFirstAcceptor (b := t) (i := 1) hnot]
  norm_num

-- **Payments are counted in original units.** The mechanism posting `a₀ = 2` to bidder 0 first is
-- admissible and earns `2`, so the prophet prices earn at least `1` in every order: the bound
-- counts the lower endpoint that every buyer of bidder 0 pays.
example (σ : Equiv.Perm (Fin 2)) :
    1 ≤ sequentialPostedPriceRevenue (valueLaw (fU aA bA) aA bA) σ
      (prophetPriceIcc (hRU habA)) := by
  have h := half_integral_sum_pay_le_sequentialPostedPriceRevenue_Icc haA habA (fU_cont aA bA)
    (fU_pos habA) (fU_one habA) (fU_reg habA) σ
    (isFeasibleBICIRIcc_sequentialPostedPrice haA habA (fU_cont aA bA) (fU_pos habA)
      (fU_one habA) 1 ![2, 2])
  have h2 := revenue_two_A
  unfold sequentialPostedPriceRevenue at h2
  rw [h2] at h
  exact le_trans (by norm_num) h

/-! ## Mixed zero and positive lower endpoints: `[0, 1]` and `[2, 3]` -/

private def aM : Fin 2 → ℝ := ![0, 2]
private def bM : Fin 2 → ℝ := ![1, 3]

private theorem habM : ∀ i, aM i < bM i := by
  intro i; fin_cases i <;> norm_num [aM, bM]

private theorem haM : ∀ i, 0 ≤ aM i := by
  intro i; fin_cases i <;> norm_num [aM]

example (σ : Equiv.Perm (Fin 2)) {p x : (Fin 2 → ℝ) → Fin 2 → ℝ}
    (hadm : SingleItemOptimalAuction.IsFeasibleBICIRIcc (fU aM bM) aM bM p x) :
    (∫ t, ∑ i, x t i ∂(Measure.pi (valueLaw (fU aM bM) aM bM))) / 2 ≤
      sequentialPostedPriceRevenue (valueLaw (fU aM bM) aM bM) σ (prophetPriceIcc (hRU habM)) :=
  half_integral_sum_pay_le_sequentialPostedPriceRevenue_Icc haM habM (fU_cont aM bM) (fU_pos habM)
    (fU_one habM) (fU_reg habM) σ hadm

/-! ## Boundary: no bidders -/

-- With no bidders the optimal revenue is `0`, and the theorem holds with all hypotheses vacuous.
example (f : Fin 0 → ℝ → ℝ) (a b : Fin 0 → ℝ) (hf1 : ∀ i, ∫ t in a i..b i, f i t = 1)
    (σ : Equiv.Perm (Fin 0)) :
    ∫ t, ∑ i, SingleItemOptimalAuction.optimalPayIcc f a b hf1 t i
        ∂(Measure.pi (valueLaw f a b)) = 0 ∧
    (∫ t, ∑ i, SingleItemOptimalAuction.optimalPayIcc f a b hf1 t i
        ∂(Measure.pi (valueLaw f a b))) / 2 ≤
      sequentialPostedPriceRevenue (valueLaw f a b) σ
        (prophetPriceIcc (RegularValues.of_continuousOn (fun i => i.elim0) (fun i => i.elim0)
          (fun i => i.elim0) hf1 (fun i => i.elim0))) :=
  ⟨by simp only [Finset.univ_eq_empty, Finset.sum_empty, integral_zero],
    half_integral_sum_optimalPayIcc_le_sequentialPostedPriceRevenue (fun i => i.elim0)
      (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0) hf1 (fun i => i.elim0) σ⟩

end MathlibExtTest.GameTheory.MechanismDesign.SequentialPostedPriceProphetIcc
