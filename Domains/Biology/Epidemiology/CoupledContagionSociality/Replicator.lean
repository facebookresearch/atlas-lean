/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.CoupledContagionSociality.Basic
public import Domains.Biology.Epidemiology.ProportionateMixingSIS
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue

/-!
# Sociality under a beneficial and a costly contagion: dimorphic competition

A mutant strategy with good-contagion reproduction number `R_m` at frequency `f` competes with a
resident strategy with reproduction number `R_r`. Contacts mix in proportion to contact rates, so
each contagion follows the two-group SIS dynamics of
`Domains.Biology.Epidemiology.ProportionateMixingSIS`, with population fractions `(f, 1 - f)`
(`strategyFractions`), reproduction numbers `(R_m, R_r)` for the good contagion and
`(c R_m, c R_r)` for the bad one (`strategyR`), and net reproduction number
`R_net = (f R_m² + (1 - f) R_r²) / (f R_m + (1 - f) R_r)`. Their equilibrium prevalences
(`goodPrevalence`, `badPrevalence`) give each strategy a Cobb–Douglas utility
(`strategyUtility`), and the mutant frequency follows the replicator equation
`f' = f (1 - f) (U_m(f) - U_r(f))` (`replicatorField`).

## Main results

* `socialDilemma_sociality`: the page theorem, collecting the monomorphic stability, the social
  optimum, the dimorphic threshold, the proposition on pairwise competition, the evolutionarily
  stable sociality and the ordering of `R_ESS` and `R_opt`, for Cobb–Douglas and for general
  utilities.

## Implementation notes

* The analysis of pairwise competition is the undocumented `pairwise_competition`.
* For `R_m > R_r`, the endemic force of infection `Λ(f)` increases strictly with `f`
  (`endemicForce_lt`): at its root, the two terms of
  `f R_m (R_m / (1 + R_m Λ) - 1) + (1 - f) R_r (R_r / (1 + R_r Λ) - 1) = 0` have opposite signs, the
  first positive, so raising `f` makes the left side positive. Then
  `log U_m - log U_r = α (log(R_m/R_r) + log((1 + R_r Λ)/(1 + R_m Λ))) +
  (1 - α) log((1 + c R_r Λ_b)/(1 + c R_m Λ_b))` decreases strictly. Relabeling the strategies
  (`ProportionateMixingSIS.endemicForce_comp_equiv`) gives the case `R_m < R_r`.
* The utilities are continuous in `f` on `(0, 1)`, through
  `ProportionateMixingSIS.continuousOn_endemicForce`, which provides the interior equilibrium by
  the intermediate value theorem. The replicator analysis needs no uniqueness of solutions: a
  solution stays in `(0, 1)` because `|U_m - U_r| ≤ 1` bounds its logarithmic rates, cannot cross
  an equilibrium where the field changes sign from positive to negative, and moves monotonically
  to it.

## References

* D. B. Cooney, D. H. Morris, S. A. Levin, D. I. Rubenstein and P. Romanczuk, "Social dilemmas of
  sociality due to beneficial and costly contagion", PLoS Comput. Biol. 18(11) (2022), e1010670:
  Eqs. (9)–(12), Proposition 1, and Section A.3 of S1 Text.
-/

@[expose] public section

open Real Filter Set
open scoped Topology

namespace Domains.Biology.Epidemiology.CoupledContagionSociality

open MathlibExt.Dynamics.EquilibriumStability Domains.Biology.Epidemiology.ProportionateMixingSIS

/-! ### The dimorphic model -/

-- The population fractions `(f, 1 - f)` of mutants and residents.
def strategyFractions (f : ℝ) : Fin 2 → ℝ := ![f, 1 - f]

-- The reproduction numbers `(R_m, R_r)` of mutants and residents.
def strategyR (Rm Rr : ℝ) : Fin 2 → ℝ := ![Rm, Rr]

/-- **Dimorphic prevalence of the good contagion.** The equilibrium prevalence of the good contagion
among mutants (`i = 0`) and residents (`i = 1`), at mutant frequency `f`, for good-contagion
reproduction numbers `R_m` and `R_r` and contacts mixing in proportion to contact rates: the
endemic equilibrium when the net reproduction number exceeds `1`, and `0` otherwise.

Source: introduced here, for the equilibrium `Î^(g)_m, Î^(g)_r` of D. B. Cooney, D. H. Morris,
S. A. Levin, D. I. Rubenstein and P. Romanczuk, "Social dilemmas of sociality due to beneficial and
costly contagion", PLoS Comput. Biol. 18(11) (2022), e1010670, after Eq. (10). -/
noncomputable def goodPrevalence (Rm Rr f : ℝ) (i : Fin 2) : ℝ :=
  endemicPrevalence (strategyFractions f) (strategyR Rm Rr) i

/-- **Dimorphic prevalence of the bad contagion.** The equilibrium prevalence of the bad contagion
among mutants (`i = 0`) and residents (`i = 1`), at mutant frequency `f`, for good-contagion
reproduction numbers `R_m` and `R_r` and relative transmissibility `c`, so bad-contagion
reproduction numbers `c R_m` and `c R_r`.

Source: introduced here, for the equilibrium `Î^(b)_m, Î^(b)_r` of D. B. Cooney, D. H. Morris,
S. A. Levin, D. I. Rubenstein and P. Romanczuk, "Social dilemmas of sociality due to beneficial and
costly contagion", PLoS Comput. Biol. 18(11) (2022), e1010670, after Eq. (10). -/
noncomputable def badPrevalence (c Rm Rr f : ℝ) (i : Fin 2) : ℝ :=
  endemicPrevalence (strategyFractions f) (strategyR (c * Rm) (c * Rr)) i

/-- **Utility of a strategy in a dimorphic population.** The Cobb–Douglas utility
`U_i(f) = (Î^(g)_i)^α (1 - Î^(b)_i)^{1 - α}` of mutants (`i = 0`) and residents (`i = 1`) at mutant
frequency `f`.

Source: introduced here, for the utilities `U_m(f), U_r(f)` of D. B. Cooney, D. H. Morris,
S. A. Levin, D. I. Rubenstein and P. Romanczuk, "Social dilemmas of sociality due to beneficial and
costly contagion", PLoS Comput. Biol. 18(11) (2022), e1010670, Eq. (11). -/
noncomputable def strategyUtility (α c Rm Rr f : ℝ) (i : Fin 2) : ℝ :=
  cobbDouglasUtility α (goodPrevalence Rm Rr f i) (1 - badPrevalence c Rm Rr f i)

/-- **Replicator equation for sociality.** The field `f (1 - f) (U_m(f) - U_r(f))` of the mutant
frequency `f`.

Source: introduced here, for the replicator equation of D. B. Cooney, D. H. Morris, S. A. Levin,
D. I. Rubenstein and P. Romanczuk, "Social dilemmas of sociality due to beneficial and costly
contagion", PLoS Comput. Biol. 18(11) (2022), e1010670, Eq. (12). -/
noncomputable def replicatorField (α c Rm Rr f : ℝ) : ℝ :=
  f * (1 - f) * (strategyUtility α c Rm Rr f 0 - strategyUtility α c Rm Rr f 1)

/-! ### Elementary facts -/

-- Interior frequencies give positive population fractions.
theorem strategyFractions_pos {f : ℝ} (hf : f ∈ Ioo (0 : ℝ) 1) (i : Fin 2) :
    0 < strategyFractions f i := by
  fin_cases i
  · exact hf.1
  · simp [strategyFractions]; linarith [hf.2]

-- Positive reproduction numbers.
theorem strategyR_pos {Rm Rr : ℝ} (hm : 0 < Rm) (hr : 0 < Rr) (i : Fin 2) :
    0 < strategyR Rm Rr i := by
  fin_cases i
  · exact hm
  · exact hr

-- The net reproduction number of two strategies.
theorem netReproductionNumber_strategy (f Rm Rr : ℝ) :
    netReproductionNumber (strategyFractions f) (strategyR Rm Rr) =
      (f * Rm ^ 2 + (1 - f) * Rr ^ 2) / (f * Rm + (1 - f) * Rr) := by
  simp [netReproductionNumber, strategyFractions, strategyR, Fin.sum_univ_two]

-- Scaling both reproduction numbers by `c` scales `R_net` by `c`.
theorem netReproductionNumber_strategy_mul {c : ℝ} (hc : c ≠ 0) (f Rm Rr : ℝ) :
    netReproductionNumber (strategyFractions f) (strategyR (c * Rm) (c * Rr)) =
      c * netReproductionNumber (strategyFractions f) (strategyR Rm Rr) := by
  rw [netReproductionNumber_strategy, netReproductionNumber_strategy]
  by_cases h : f * Rm + (1 - f) * Rr = 0
  · have h' : f * (c * Rm) + (1 - f) * (c * Rr) = 0 := by linear_combination c * h
    rw [h, h', div_zero, div_zero, mul_zero]
  · have h' : f * (c * Rm) + (1 - f) * (c * Rr) ≠ 0 := by
      intro h''
      apply h
      have : c * (f * Rm + (1 - f) * Rr) = 0 := by linear_combination h''
      exact (mul_eq_zero.1 this).resolve_left hc
    field_simp

-- Under the proposition's hypotheses, the good contagion spreads at every interior frequency.
theorem one_lt_netReproductionNumber {f Rm Rr : ℝ} (hf : f ∈ Ioo (0 : ℝ) 1) (hm : 1 ≤ Rm)
    (hr : 1 ≤ Rr) (h1 : 1 < Rm ∨ 1 < Rr) :
    1 < netReproductionNumber (strategyFractions f) (strategyR Rm Rr) := by
  rw [netReproductionNumber_strategy]
  have hE : 0 < f * Rm + (1 - f) * Rr := by nlinarith [hf.1, hf.2]
  rw [lt_div_iff₀ hE, one_mul]
  have h1f : 0 < 1 - f := by linarith [hf.2]
  rcases h1 with h | h
  · nlinarith [mul_pos hf.1 (mul_pos (by linarith : (0 : ℝ) < Rm) (by linarith : (0 : ℝ) < Rm - 1)),
      mul_nonneg h1f.le (mul_nonneg (by linarith : (0 : ℝ) ≤ Rr) (by linarith : (0 : ℝ) ≤ Rr - 1))]
  · nlinarith [mul_pos h1f (mul_pos (by linarith : (0 : ℝ) < Rr) (by linarith : (0 : ℝ) < Rr - 1)),
      mul_nonneg hf.1.le (mul_nonneg (by linarith : (0 : ℝ) ≤ Rm) (by linarith : (0 : ℝ) ≤ Rm - 1))]

-- Relabeling the two strategies.
private theorem strategy_swap (f Rm Rr : ℝ) :
    strategyFractions f = strategyFractions (1 - f) ∘ Equiv.swap 0 1 ∧
      strategyR Rm Rr = strategyR Rr Rm ∘ Equiv.swap 0 1 := by
  constructor <;> funext i <;> fin_cases i <;> simp [strategyFractions, strategyR]

-- Relabeling the two strategies.
theorem strategyUtility_swap (α c Rm Rr f : ℝ) (i : Fin 2) :
    strategyUtility α c Rm Rr f i = strategyUtility α c Rr Rm (1 - f) (Equiv.swap 0 1 i) := by
  obtain ⟨hq, hR⟩ := strategy_swap f Rm Rr
  obtain ⟨-, hRc⟩ := strategy_swap f (c * Rm) (c * Rr)
  simp only [strategyUtility, goodPrevalence, badPrevalence]
  rw [hq, hR, hRc, endemicPrevalence_comp_equiv, endemicPrevalence_comp_equiv]

/-! ### The force of infection increases with the frequency of the more social strategy -/

-- The two-group form of `∑_j w_j R_j / (1 + R_j Λ) - 1`.
private theorem ratioSum_strategy_sub_one {f A B Λ : ℝ} (hf : f ∈ Ioo (0 : ℝ) 1) (hA : 0 < A)
    (hB : 0 < B) (hΛ : 0 ≤ Λ) :
    ratioSum (strategyFractions f) (strategyR A B) Λ - 1 =
      (f * A * (A / (1 + A * Λ) - 1) + (1 - f) * B * (B / (1 + B * Λ) - 1)) /
        (f * A + (1 - f) * B) := by
  have hE : 0 < f * A + (1 - f) * B := by nlinarith [hf.1, hf.2]
  have h1 : 0 < 1 + A * Λ := by positivity
  have h2 : 0 < 1 + B * Λ := by positivity
  simp only [ratioSum, contactWeight, strategyFractions, strategyR, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  field_simp
  ring

-- At a positive root for the frequency `f₁`, the left side is positive for any larger frequency.
private theorem ratioSum_gt_one {f₁ f₂ A B Λ : ℝ} (hf₁ : f₁ ∈ Ioo (0 : ℝ) 1)
    (hf₂ : f₂ ∈ Ioo (0 : ℝ) 1) (h12 : f₁ < f₂) (hAB : B < A) (hB : 0 < B) (hΛ : 0 ≤ Λ)
    (hroot : ratioSum (strategyFractions f₁) (strategyR A B) Λ = 1) :
    1 < ratioSum (strategyFractions f₂) (strategyR A B) Λ := by
  have hA : 0 < A := hB.trans hAB
  have h1 := ratioSum_strategy_sub_one hf₁ hA hB hΛ
  have h2 := ratioSum_strategy_sub_one hf₂ hA hB hΛ
  rw [hroot, sub_self] at h1
  set a := A * (A / (1 + A * Λ) - 1) with ha
  set b := B * (B / (1 + B * Λ) - 1) with hb
  have hE₁ : 0 < f₁ * A + (1 - f₁) * B := by nlinarith [hf₁.1, hf₁.2]
  have hE₂ : 0 < f₂ * A + (1 - f₂) * B := by nlinarith [hf₂.1, hf₂.2]
  have hzero : f₁ * a + (1 - f₁) * b = 0 := by
    have := h1.symm
    rw [div_eq_zero_iff] at this
    rcases this with h | h
    · rw [ha, hb]; linarith
    · linarith
  -- `A / (1 + A Λ) - 1 > B / (1 + B Λ) - 1`
  have hdiff : B / (1 + B * Λ) - 1 < A / (1 + A * Λ) - 1 := by
    have h1' : 0 < 1 + A * Λ := by positivity
    have h2' : 0 < 1 + B * Λ := by positivity
    rw [sub_lt_sub_iff_right, div_lt_div_iff₀ h2' h1']
    nlinarith
  have hb0 : b < 0 := by
    by_contra! hb0
    have : 0 ≤ B / (1 + B * Λ) - 1 := by
      by_contra! h
      have : b < 0 := mul_neg_of_pos_of_neg hB h
      linarith
    have ha0 : 0 < a := mul_pos hA (by linarith)
    have : 0 < f₁ * a + (1 - f₁) * b :=
      add_pos_of_pos_of_nonneg (mul_pos hf₁.1 ha0) (mul_nonneg (by linarith [hf₁.2]) hb0)
    linarith
  have ha0 : 0 < a := by
    have : f₁ * a = -((1 - f₁) * b) := by linarith
    have hpos : 0 < -((1 - f₁) * b) := by
      have := mul_neg_of_pos_of_neg (by linarith [hf₁.2] : (0 : ℝ) < 1 - f₁) hb0
      linarith
    rw [← this] at hpos
    exact pos_of_mul_pos_right hpos hf₁.1.le
  have hnum : 0 < f₂ * a + (1 - f₂) * b := by
    have : f₂ * a + (1 - f₂) * b = (f₁ * a + (1 - f₁) * b) + (f₂ - f₁) * (a - b) := by ring
    rw [this, hzero, zero_add]
    exact mul_pos (by linarith) (by linarith)
  have : 0 < ratioSum (strategyFractions f₂) (strategyR A B) Λ - 1 := by
    rw [h2]
    have : f₂ * A * (A / (1 + A * Λ) - 1) + (1 - f₂) * B * (B / (1 + B * Λ) - 1) =
        f₂ * a + (1 - f₂) * b := by rw [ha, hb]; ring
    rw [this]
    exact div_pos hnum hE₂
  linarith

-- For `A > B > 0`, the endemic force of infection increases strictly with the frequency `f` of
-- the strategy with reproduction number `A`, once the contagion spreads.
theorem endemicForce_lt {f₁ f₂ A B : ℝ} (hf₁ : f₁ ∈ Ioo (0 : ℝ) 1) (hf₂ : f₂ ∈ Ioo (0 : ℝ) 1)
    (h12 : f₁ < f₂) (hAB : B < A) (hB : 0 < B)
    (h1 : 1 < netReproductionNumber (strategyFractions f₁) (strategyR A B)) :
    endemicForce (strategyFractions f₁) (strategyR A B) <
      endemicForce (strategyFractions f₂) (strategyR A B) := by
  have hA : 0 < A := hB.trans hAB
  have hq₁ := strategyFractions_pos hf₁
  have hq₂ := strategyFractions_pos hf₂
  have hR := strategyR_pos hA hB
  obtain ⟨hΛ₁, -, hroot⟩ := endemicForce_spec hq₁ hR h1
  set Λ₁ := endemicForce (strategyFractions f₁) (strategyR A B)
  have hgt := ratioSum_gt_one hf₁ hf₂ h12 hAB hB hΛ₁.le hroot
  have hanti := ratioSum_strictAntiOn hq₂ hR
  have h2 : 1 < netReproductionNumber (strategyFractions f₂) (strategyR A B) := by
    rw [← ratioSum_zero]
    exact hgt.trans (hanti (mem_Ici.2 le_rfl) (mem_Ici.2 hΛ₁.le) hΛ₁)
  obtain ⟨hΛ₂, -, hroot₂⟩ := endemicForce_spec hq₂ hR h2
  by_contra! hle
  have := hanti.antitoneOn (mem_Ici.2 hΛ₂.le) (mem_Ici.2 hΛ₁.le) hle
  linarith

-- For `A > B > 0`, the endemic force of infection is monotone in the frequency of `A`.
theorem endemicForce_le {f₁ f₂ A B : ℝ} (hf₁ : f₁ ∈ Ioo (0 : ℝ) 1) (hf₂ : f₂ ∈ Ioo (0 : ℝ) 1)
    (h12 : f₁ ≤ f₂) (hAB : B < A) (hB : 0 < B) :
    endemicForce (strategyFractions f₁) (strategyR A B) ≤
      endemicForce (strategyFractions f₂) (strategyR A B) := by
  rcases eq_or_lt_of_le h12 with rfl | h12
  · exact le_rfl
  rcases le_or_gt (netReproductionNumber (strategyFractions f₁) (strategyR A B)) 1 with h | h
  · rw [endemicForce_eq_zero (strategyFractions_pos hf₁) (strategyR_pos (hB.trans hAB) hB) h]
    exact endemicForce_nonneg (strategyFractions_pos hf₂) (strategyR_pos (hB.trans hAB) hB)
  · exact (endemicForce_lt hf₁ hf₂ h12 hAB hB h).le

/-! ### The log-utility difference -/

private theorem logRatio_strictAntiOn {A B : ℝ} (hB : 0 ≤ B) (hAB : B < A) :
    StrictAntiOn (fun Λ => log (1 + B * Λ) - log (1 + A * Λ)) (Ici 0) := by
  have hA : 0 < A := hB.trans_lt hAB
  have hd : ∀ Λ, 0 ≤ Λ → HasDerivAt (fun Λ => log (1 + B * Λ) - log (1 + A * Λ))
      (B / (1 + B * Λ) - A / (1 + A * Λ)) Λ := by
    intro Λ hΛ
    have h1 : 0 < 1 + B * Λ := by positivity
    have h2 : 0 < 1 + A * Λ := by positivity
    have hb : HasDerivAt (fun Λ => 1 + B * Λ) B Λ := by
      simpa using ((hasDerivAt_id Λ).const_mul B).const_add 1
    have ha : HasDerivAt (fun Λ => 1 + A * Λ) A Λ := by
      simpa using ((hasDerivAt_id Λ).const_mul A).const_add 1
    exact (hb.log h1.ne').sub (ha.log h2.ne')
  refine strictAntiOn_of_hasDerivWithinAt_neg (f' := fun Λ => B / (1 + B * Λ) - A / (1 + A * Λ))
    (convex_Ici 0) (fun Λ hΛ => (hd Λ hΛ).continuousAt.continuousWithinAt) (fun Λ hΛ => ?_)
    (fun Λ hΛ => ?_)
  · rw [interior_Ici] at hΛ; exact (hd Λ (le_of_lt hΛ)).hasDerivWithinAt
  · rw [interior_Ici] at hΛ
    have hΛ0 : 0 < Λ := hΛ
    have h1 : 0 < 1 + B * Λ := by positivity
    have h2 : 0 < 1 + A * Λ := by positivity
    rw [sub_neg, div_lt_div_iff₀ h1 h2]
    nlinarith

-- The log-utility of a strategy in terms of the two forces of infection.
private theorem log_strategyUtility {α c Rm Rr f : ℝ} (hf : f ∈ Ioo (0 : ℝ) 1) (hc : 0 < c)
    (hm : 0 < Rm) (hr : 0 < Rr)
    (hΛ : 0 < endemicForce (strategyFractions f) (strategyR Rm Rr)) (i : Fin 2) :
    log (strategyUtility α c Rm Rr f i) =
      α * (log (strategyR Rm Rr i) + log (endemicForce (strategyFractions f) (strategyR Rm Rr)) -
          log (1 + strategyR Rm Rr i * endemicForce (strategyFractions f) (strategyR Rm Rr))) -
        (1 - α) * log (1 + strategyR (c * Rm) (c * Rr) i *
          endemicForce (strategyFractions f) (strategyR (c * Rm) (c * Rr))) := by
  set Λ := endemicForce (strategyFractions f) (strategyR Rm Rr)
  set Λb := endemicForce (strategyFractions f) (strategyR (c * Rm) (c * Rr))
  have hΛb : 0 ≤ Λb := endemicForce_nonneg (strategyFractions_pos hf)
    (strategyR_pos (mul_pos hc hm) (mul_pos hc hr))
  have hRi : 0 < strategyR Rm Rr i := strategyR_pos hm hr i
  have hRci : 0 < strategyR (c * Rm) (c * Rr) i := strategyR_pos (mul_pos hc hm) (mul_pos hc hr) i
  have hd1 : 0 < 1 + strategyR Rm Rr i * Λ := by positivity
  have hd2 : 0 < 1 + strategyR (c * Rm) (c * Rr) i * Λb := by positivity
  have hS : 1 - badPrevalence c Rm Rr f i = 1 / (1 + strategyR (c * Rm) (c * Rr) i * Λb) := by
    have key : ∀ y : ℝ, 0 < 1 + y → 1 - y / (1 + y) = 1 / (1 + y) := fun y hy => by
      field_simp
      ring
    exact key _ hd2
  rw [strategyUtility, cobbDouglasUtility, hS, goodPrevalence, endemicPrevalence,
    log_mul (by positivity) (by positivity), log_rpow (by positivity), log_rpow (by positivity),
    log_div (by positivity) hd1.ne', log_mul hRi.ne' hΛ.ne', log_div one_ne_zero hd2.ne', log_one]
  ring

-- The log-utility difference for `R_m > R_r`.
private theorem logUtility_diff_strictAntiOn_of_lt {α c Rm Rr : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hc : 0 < c) (hm : 1 ≤ Rm) (hr : 1 ≤ Rr) (hlt : Rr < Rm) :
    StrictAntiOn (fun f => log (strategyUtility α c Rm Rr f 0) -
      log (strategyUtility α c Rm Rr f 1)) (Ioo 0 1) := by
  have hr0 : 0 < Rr := by linarith
  have hm0 : 0 < Rm := by linarith
  have hspread : ∀ f ∈ Ioo (0 : ℝ) 1,
      0 < endemicForce (strategyFractions f) (strategyR Rm Rr) := fun f hf =>
    (endemicForce_pos_iff (strategyFractions_pos hf) (strategyR_pos hm0 hr0)).2
      (one_lt_netReproductionNumber hf hm hr (Or.inl (hr.trans_lt hlt)))
  have hdiff : ∀ f ∈ Ioo (0 : ℝ) 1, log (strategyUtility α c Rm Rr f 0) -
      log (strategyUtility α c Rm Rr f 1) =
        α * (log Rm - log Rr +
          (log (1 + Rr * endemicForce (strategyFractions f) (strategyR Rm Rr)) -
            log (1 + Rm * endemicForce (strategyFractions f) (strategyR Rm Rr)))) +
        (1 - α) * (log (1 + (c * Rr) *
            endemicForce (strategyFractions f) (strategyR (c * Rm) (c * Rr))) -
          log (1 + (c * Rm) *
            endemicForce (strategyFractions f) (strategyR (c * Rm) (c * Rr)))) := by
    intro f hf
    rw [log_strategyUtility hf hc hm0 hr0 (hspread f hf),
      log_strategyUtility hf hc hm0 hr0 (hspread f hf)]
    simp only [strategyR, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  intro f₁ hf₁ f₂ hf₂ h12
  simp only
  rw [hdiff f₁ hf₁, hdiff f₂ hf₂]
  have hg := logRatio_strictAntiOn hr0.le hlt (mem_Ici.2 (hspread f₁ hf₁).le)
    (mem_Ici.2 (hspread f₂ hf₂).le) (endemicForce_lt hf₁ hf₂ h12 hlt hr0
      (one_lt_netReproductionNumber hf₁ hm hr (Or.inl (hr.trans_lt hlt))))
  have hcr : 0 < c * Rr := mul_pos hc hr0
  have hb := (logRatio_strictAntiOn hcr.le (mul_lt_mul_of_pos_left hlt hc)).antitoneOn
    (mem_Ici.2 (endemicForce_nonneg (strategyFractions_pos hf₁)
      (strategyR_pos (mul_pos hc hm0) hcr)))
    (mem_Ici.2 (endemicForce_nonneg (strategyFractions_pos hf₂)
      (strategyR_pos (mul_pos hc hm0) hcr)))
    (endemicForce_le hf₁ hf₂ h12.le (mul_lt_mul_of_pos_left hlt hc) hcr)
  simp only at hg hb
  have h1 : 0 < 1 - α := by linarith
  nlinarith [mul_lt_mul_of_pos_left hg hα0, mul_le_mul_of_nonneg_left hb h1.le]

/-- The log-utility difference decreases strictly in the mutant frequency. -/
private theorem logUtility_diff_strictAntiOn {α c Rm Rr : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hc : 0 < c) (hm : 1 ≤ Rm) (hr : 1 ≤ Rr) (hne : Rr ≠ Rm) :
    StrictAntiOn (fun f => log (strategyUtility α c Rm Rr f 0) -
      log (strategyUtility α c Rm Rr f 1)) (Ioo 0 1) := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact logUtility_diff_strictAntiOn_of_lt hα0 hα1 hc hm hr hlt
  · have h := logUtility_diff_strictAntiOn_of_lt (c := c) hα0 hα1 hc hr hm hgt
    intro f₁ hf₁ f₂ hf₂ h12
    have hf₁' : 1 - f₁ ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hf₁.2], by linarith [hf₁.1]⟩
    have hf₂' : 1 - f₂ ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hf₂.2], by linarith [hf₂.1]⟩
    have := h hf₂' hf₁' (by linarith)
    simp only at this ⊢
    rw [strategyUtility_swap α c Rm Rr f₁ 0, strategyUtility_swap α c Rm Rr f₁ 1,
      strategyUtility_swap α c Rm Rr f₂ 0, strategyUtility_swap α c Rm Rr f₂ 1]
    simp only [Equiv.swap_apply_left, Equiv.swap_apply_right]
    linarith

/-! ### Continuity and bounds of the utilities -/

private theorem strategyUtility_mem_Icc {α c Rm Rr : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hc : 0 < c)
    (hm : 0 < Rm) (hr : 0 < Rr) (f : ℝ) (i : Fin 2) :
    strategyUtility α c Rm Rr f i ∈ Icc (0 : ℝ) 1 := by
  have hI : ∀ (R : Fin 2 → ℝ), (∀ j, 0 < R j) → endemicPrevalence (strategyFractions f) R i ∈
      Icc (0 : ℝ) 1 := by
    intro R hR
    have hΛ := endemicForce_mem_Icc (strategyFractions f) R
    have := hR i
    have hd : 0 < 1 + R i * endemicForce (strategyFractions f) R := by nlinarith [hΛ.1]
    refine ⟨div_nonneg (mul_nonneg this.le hΛ.1) hd.le, ?_⟩
    rw [endemicPrevalence, div_le_one hd]
    linarith
  have hg := hI _ (strategyR_pos hm hr)
  have hb := hI _ (strategyR_pos (mul_pos hc hm) (mul_pos hc hr))
  simp only [strategyUtility, cobbDouglasUtility, goodPrevalence, badPrevalence]
  have h1 : 0 ≤ 1 - endemicPrevalence (strategyFractions f) (strategyR (c * Rm) (c * Rr)) i := by
    linarith [hb.2]
  have h2 : 1 - endemicPrevalence (strategyFractions f) (strategyR (c * Rm) (c * Rr)) i ≤ 1 := by
    linarith [hb.1]
  refine ⟨mul_nonneg (rpow_nonneg hg.1 _) (rpow_nonneg h1 _), ?_⟩
  calc _ ≤ (1 : ℝ) * 1 := mul_le_mul (rpow_le_one hg.1 hg.2 hα0.le)
        (rpow_le_one h1 h2 (by linarith)) (rpow_nonneg h1 _) zero_le_one
    _ = 1 := one_mul 1

private theorem strategyUtility_pos {α c Rm Rr f : ℝ} (hc : 0 < c) (hm : 0 < Rm) (hr : 0 < Rr)
    (hΛ : 0 < endemicForce (strategyFractions f) (strategyR Rm Rr))
    (i : Fin 2) : 0 < strategyUtility α c Rm Rr f i := by
  have hΛb := endemicForce_mem_Icc (strategyFractions f) (strategyR (c * Rm) (c * Rr))
  have hRi := strategyR_pos hm hr i
  have hRci := strategyR_pos (mul_pos hc hm) (mul_pos hc hr) i
  have hd2 : 0 < 1 + strategyR (c * Rm) (c * Rr) i *
      endemicForce (strategyFractions f) (strategyR (c * Rm) (c * Rr)) := by nlinarith [hΛb.1]
  have hS : 0 < 1 - badPrevalence c Rm Rr f i := by
    simp only [badPrevalence, endemicPrevalence]
    rw [sub_pos, div_lt_one hd2]
    linarith
  have hI : 0 < goodPrevalence Rm Rr f i := by
    simp only [goodPrevalence, endemicPrevalence]
    positivity
  simp only [strategyUtility, cobbDouglasUtility]
  positivity

private theorem continuousOn_strategyUtility {α c Rm Rr : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hc : 0 < c) (hm : 0 < Rm) (hr : 0 < Rr) (i : Fin 2) :
    ContinuousOn (fun f => strategyUtility α c Rm Rr f i) (Ioo 0 1) := by
  have hq : ContinuousOn strategyFractions (Ioo 0 1) := by
    refine continuous_pi (fun j => ?_) |>.continuousOn
    fin_cases j
    · simp only [strategyFractions]; fun_prop
    · simp only [strategyFractions]; fun_prop
  have hmaps : MapsTo strategyFractions (Ioo 0 1) {q | ∀ j, 0 < q j} :=
    fun f hf => strategyFractions_pos hf
  have hΛ : ∀ R : Fin 2 → ℝ, (∀ j, 0 < R j) →
      ContinuousOn (fun f => endemicForce (strategyFractions f) R) (Ioo 0 1) :=
    fun R hR => (continuousOn_endemicForce hR).comp hq hmaps
  have hprev : ∀ R : Fin 2 → ℝ, (∀ j, 0 < R j) →
      ContinuousOn (fun f => endemicPrevalence (strategyFractions f) R i) (Ioo 0 1) := by
    intro R hR
    refine ((continuousOn_const.mul (hΛ R hR)).div (continuousOn_const.add
      (continuousOn_const.mul (hΛ R hR))) fun f hf => ?_)
    have := (endemicForce_mem_Icc (strategyFractions f) R).1
    have := hR i
    positivity
  have hg := hprev _ (strategyR_pos hm hr)
  have hb := hprev _ (strategyR_pos (mul_pos hc hm) (mul_pos hc hr))
  simp only [strategyUtility, cobbDouglasUtility, goodPrevalence, badPrevalence]
  exact (hg.rpow_const fun _ _ => Or.inr hα0.le).mul
    ((continuousOn_const.sub hb).rpow_const fun _ _ => Or.inr (by linarith))

/-! ### The replicator dynamics of a frequency -/

section Replicator

variable {G : ℝ → ℝ} {x : ℝ → ℝ}

-- Solutions of `x' = x (1 - x) G(x)` with `|G| ≤ 1` stay in `(0, 1)`.
private theorem mem_Ioo_of_replicator (hGb : ∀ y, |G y| ≤ 1)
    (hx : IsIntegralCurveOn x (fun _ y => y * (1 - y) * G y) (Ici 0)) (hx0 : x 0 ∈ Ioo (0 : ℝ) 1)
    {t : ℝ} (ht : 0 ≤ t) : x t ∈ Ioo (0 : ℝ) 1 := by
  have hcont : ContinuousOn x (Ici 0) := fun s hs => (hx s hs).continuousWithinAt
  by_contra hout
  set S := {s ∈ Icc 0 t | x s ∉ Ioo (0 : ℝ) 1} with hS
  have hSne : S.Nonempty := ⟨t, ⟨ht, le_rfl⟩, hout⟩
  have hSclosed : IsClosed S := by
    have : IsClosed {s ∈ Icc 0 t | x s ∈ (Ioo (0 : ℝ) 1)ᶜ} :=
      ((hcont.mono Icc_subset_Ici_self).preimage_isClosed_of_isClosed isClosed_Icc
        isOpen_Ioo.isClosed_compl)
    exact this
  set T := sInf S with hT
  have hTS : T ∈ S := hSclosed.csInf_mem hSne ⟨0, fun s hs => hs.1.1⟩
  have hT0 : 0 < T := by
    rcases eq_or_lt_of_le hTS.1.1 with h | h
    · exact absurd (h ▸ hx0) hTS.2
    · exact h
  have hbefore : ∀ s ∈ Ico 0 T, x s ∈ Ioo (0 : ℝ) 1 := by
    intro s hs
    by_contra h
    have : T ≤ s := csInf_le ⟨0, fun s hs => hs.1.1⟩ ⟨⟨hs.1, hs.2.le.trans hTS.1.2⟩, h⟩
    linarith [hs.2]
  -- exponential lower bounds on `x` and `1 - x` before `T`
  have hderiv : ∀ s ∈ Ioo 0 T, HasDerivAt x (x s * (1 - x s) * G (x s)) s := fun s hs =>
    (hx s (le_of_lt hs.1)).hasDerivAt (Ici_mem_nhds hs.1)
  have hlow : ∀ s ∈ Ico 0 T, x 0 * exp (-s) ≤ x s := by
    have hmono : MonotoneOn (fun s => exp s * x s) (Ico 0 T) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg
        (f' := fun s => exp s * x s + exp s * (x s * (1 - x s) * G (x s))) (convex_Ico 0 T)
        (fun s hs => ((continuous_exp.continuousAt.continuousWithinAt).mul
          ((hcont s hs.1).mono Ico_subset_Ici_self))) (fun s hs => ?_) (fun s hs => ?_)
      · rw [interior_Ico] at hs
        exact ((hasDerivAt_exp s).mul (hderiv s hs)).hasDerivWithinAt
      · rw [interior_Ico] at hs
        have hxs := hbefore s ⟨le_of_lt hs.1, hs.2⟩
        have hG := abs_le.1 (hGb (x s))
        have : -(x s) ≤ x s * (1 - x s) * G (x s) := by
          have h1 : 0 ≤ x s * (1 - x s) := mul_nonneg hxs.1.le (by linarith [hxs.2])
          have h2 : x s * (1 - x s) ≤ x s := by nlinarith [hxs.1]
          nlinarith [hG.1]
        have := exp_pos s
        nlinarith
    intro s hs
    have := hmono ⟨le_rfl, hT0⟩ hs hs.1
    simp only [exp_zero, one_mul] at this
    rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos s), mul_comm]
    exact this
  have hlow' : ∀ s ∈ Ico 0 T, (1 - x 0) * exp (-s) ≤ 1 - x s := by
    have hmono : MonotoneOn (fun s => exp s * (1 - x s)) (Ico 0 T) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg
        (f' := fun s => exp s * (1 - x s) + exp s * -(x s * (1 - x s) * G (x s)))
        (convex_Ico 0 T) (fun s hs => ((continuous_exp.continuousAt.continuousWithinAt).mul
          (continuousWithinAt_const.sub ((hcont s hs.1).mono Ico_subset_Ici_self))))
        (fun s hs => ?_) (fun s hs => ?_)
      · rw [interior_Ico] at hs
        exact ((hasDerivAt_exp s).mul ((hderiv s hs).const_sub 1)).hasDerivWithinAt
      · rw [interior_Ico] at hs
        have hxs := hbefore s ⟨le_of_lt hs.1, hs.2⟩
        have hG := abs_le.1 (hGb (x s))
        have : -(1 - x s) ≤ -(x s * (1 - x s) * G (x s)) := by
          have h1 : 0 ≤ x s * (1 - x s) := mul_nonneg hxs.1.le (by linarith [hxs.2])
          have h2 : x s * (1 - x s) ≤ 1 - x s := by nlinarith [hxs.2]
          nlinarith [hG.2]
        have := exp_pos s
        nlinarith
    intro s hs
    have := hmono ⟨le_rfl, hT0⟩ hs hs.1
    simp only [exp_zero, one_mul] at this
    rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos s), mul_comm]
    exact this
  -- pass to the limit at `T`
  have hcT : ContinuousWithinAt x (Iio T) T :=
    ((hcont T hTS.1.1).mono_of_mem_nhdsWithin (by
      filter_upwards [Ioo_mem_nhdsLT hT0] with s hs using le_of_lt hs.1))
  have hlim : Tendsto x (𝓝[<] T) (𝓝 (x T)) := hcT.tendsto
  have hev : ∀ᶠ s in 𝓝[<] T, s ∈ Ico 0 T := by
    filter_upwards [Ioo_mem_nhdsLT hT0] with s hs using ⟨le_of_lt hs.1, hs.2⟩
  have hexpT : Tendsto (fun s => exp (-s)) (𝓝[<] T) (𝓝 (exp (-T))) :=
    (continuous_exp.comp continuous_neg).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have h1 : x 0 * exp (-T) ≤ x T :=
    le_of_tendsto_of_tendsto (hexpT.const_mul (x 0)) hlim
      (hev.mono fun s hs => hlow s hs)
  have h2 : (1 - x 0) * exp (-T) ≤ 1 - x T :=
    le_of_tendsto_of_tendsto (hexpT.const_mul (1 - x 0)) (tendsto_const_nhds.sub hlim)
      (hev.mono fun s hs => hlow' s hs)
  have hp1 : 0 < x 0 * exp (-T) := mul_pos hx0.1 (exp_pos _)
  have hp2 : 0 < (1 - x 0) * exp (-T) := mul_pos (by linarith [hx0.2]) (exp_pos _)
  exact hTS.2 ⟨by linarith, by linarith⟩

-- A solution starting at or below a point `a ∈ (0, 1]` where `G` changes sign from positive to
-- negative stays between its start and `a`, increases, and tends to `a`.
private theorem tendsto_of_replicator_le (hGb : ∀ y, |G y| ≤ 1) (hGc : ContinuousOn G (Ioo 0 1))
    {a : ℝ} (ha : a ∈ Ioc (0 : ℝ) 1) (hpos : ∀ y ∈ Ioo (0 : ℝ) 1, y < a → 0 < G y)
    (hneg : ∀ y ∈ Ioo (0 : ℝ) 1, a < y → G y < 0)
    (hx : IsIntegralCurveOn x (fun _ y => y * (1 - y) * G y) (Ici 0)) (hx0 : x 0 ∈ Ioo (0 : ℝ) 1)
    (hxa : x 0 ≤ a) :
    (∀ t, 0 ≤ t → x t ∈ Icc (x 0) a) ∧ Tendsto x atTop (𝓝 a) := by
  have hin := fun t (ht : 0 ≤ t) => mem_Ioo_of_replicator hGb hx hx0 ht
  have hcont : ContinuousOn x (Ici 0) := fun s hs => (hx s hs).continuousWithinAt
  have hderiv : ∀ s, 0 < s → HasDerivAt x (x s * (1 - x s) * G (x s)) s := fun s hs =>
    (hx s (le_of_lt hs)).hasDerivAt (Ici_mem_nhds hs)
  -- no crossing of `a`
  have hle : ∀ t, 0 ≤ t → x t ≤ a := by
    intro t ht
    by_contra! hgt
    set S := {s ∈ Icc 0 t | x s ≤ a}
    have hSne : S.Nonempty := ⟨0, ⟨le_rfl, ht⟩, hxa⟩
    have hSclosed : IsClosed S :=
      (hcont.mono Icc_subset_Ici_self).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    set τ := sSup S
    have hτS : τ ∈ S := hSclosed.csSup_mem hSne ⟨t, fun s hs => hs.1.2⟩
    have hτt : τ < t := lt_of_le_of_ne hτS.1.2 (fun h => by rw [h] at hτS; linarith [hτS.2])
    have hafter : ∀ s ∈ Ioc τ t, a < x s := by
      intro s hs
      by_contra! h
      have : s ≤ τ := le_csSup ⟨t, fun s hs => hs.1.2⟩ ⟨⟨hτS.1.1.trans hs.1.le, hs.2⟩, h⟩
      linarith [hs.1]
    have hanti : AntitoneOn x (Icc τ t) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun s => x s * (1 - x s) * G (x s))
        (convex_Icc τ t) ((hcont.mono fun s hs => hτS.1.1.trans hs.1)) (fun s hs => ?_)
        (fun s hs => ?_)
      · rw [interior_Icc] at hs
        exact (hderiv s (lt_of_le_of_lt hτS.1.1 hs.1)).hasDerivWithinAt
      · rw [interior_Icc] at hs
        have hxs := hin s (hτS.1.1.trans hs.1.le)
        have := hneg (x s) hxs (hafter s ⟨hs.1, hs.2.le⟩)
        have h1 : 0 < x s * (1 - x s) := mul_pos hxs.1 (by linarith [hxs.2])
        nlinarith
    have := hanti ⟨le_rfl, hτt.le⟩ ⟨hτt.le, le_rfl⟩ hτt.le
    linarith [hτS.2]
  -- `x` increases
  have hGa : ∀ y ∈ Ioo (0 : ℝ) 1, y ≤ a → 0 ≤ G y := by
    intro y hy hya
    rcases eq_or_lt_of_le hya with h | h
    · -- `G a ≥ 0` by continuity, as `G > 0` on the left of `a`
      rw [h] at hy ⊢
      have hc : ContinuousAt G a := hGc.continuousAt (Ioo_mem_nhds hy.1 hy.2)
      have hev : ∀ᶠ z in 𝓝[<] a, 0 < G z := by
        filter_upwards [Ioo_mem_nhdsLT hy.1] with z hz using
          hpos z ⟨hz.1, hz.2.trans hy.2⟩ hz.2
      exact ge_of_tendsto (hc.tendsto.mono_left nhdsWithin_le_nhds) (hev.mono fun z hz => hz.le)
    · exact (hpos y hy h).le
  have hmono : MonotoneOn x (Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun s => x s * (1 - x s) * G (x s))
      (convex_Ici 0) hcont (fun s hs => ?_) (fun s hs => ?_)
    · rw [interior_Ici] at hs; exact (hderiv s hs).hasDerivWithinAt
    · rw [interior_Ici] at hs
      have hxs := hin s (le_of_lt hs)
      exact mul_nonneg (mul_nonneg hxs.1.le (by linarith [hxs.2]))
        (hGa (x s) hxs (hle s (le_of_lt hs)))
  have hbetween : ∀ t, 0 ≤ t → x t ∈ Icc (x 0) a := fun t ht =>
    ⟨hmono (mem_Ici.2 le_rfl) (mem_Ici.2 ht) ht, hle t ht⟩
  refine ⟨hbetween, ?_⟩
  -- `x` comes within `ε` of `a`
  have hclose : ∀ ε > 0, ∃ t₀, 0 ≤ t₀ ∧ a - ε < x t₀ := by
    intro ε hε
    by_contra! hfar
    have hx0ε : x 0 ≤ a - ε := hfar 0 le_rfl
    -- `G` has a positive minimum on `[x 0, a - ε]`
    have hsub : Icc (x 0) (a - ε) ⊆ Ioo 0 1 := fun y hy =>
      ⟨hx0.1.trans_le hy.1, by linarith [hy.2, ha.2]⟩
    obtain ⟨y₀, hy₀, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨x 0, le_rfl, hx0ε⟩
      (hGc.mono hsub)
    have hδ : 0 < G y₀ := hpos y₀ (hsub hy₀) (by linarith [hy₀.2])
    set η := x 0 * ε with hη
    have hη0 : 0 < η := mul_pos hx0.1 hε
    have hrate : ∀ s, 0 < s → G y₀ * η ≤ x s * (1 - x s) * G (x s) := by
      intro s hs
      have hxs : x s ∈ Icc (x 0) (a - ε) := ⟨(hbetween s hs.le).1, hfar s hs.le⟩
      have h1 : η ≤ x s * (1 - x s) := by
        rw [hη]
        have : ε ≤ 1 - x s := by linarith [hxs.2, ha.2]
        exact mul_le_mul hxs.1 this hε.le (hx0.1.le.trans hxs.1)
      have h2 : G y₀ ≤ G (x s) := hmin hxs
      have := mul_le_mul h1 h2 hδ.le (mul_nonneg (hx0.1.le.trans hxs.1)
        (by linarith [hxs.2, ha.2]))
      linarith
    have hgrow : MonotoneOn (fun s => x s - G y₀ * η * s) (Ici 0) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg
        (f' := fun s => x s * (1 - x s) * G (x s) - G y₀ * η * 1) (convex_Ici 0)
        (hcont.sub (continuousOn_const.mul continuousOn_id)) (fun s hs => ?_) (fun s hs => ?_)
      · rw [interior_Ici] at hs
        exact ((hderiv s hs).sub ((hasDerivAt_id s).const_mul (G y₀ * η))).hasDerivWithinAt
      · rw [interior_Ici] at hs
        have := hrate s hs
        linarith
    set t₁ := (a - x 0) / (G y₀ * η) + 1 with ht₁
    have ht₁0 : 0 ≤ t₁ := by
      have : 0 ≤ (a - x 0) / (G y₀ * η) := div_nonneg (by linarith) (mul_pos hδ hη0).le
      linarith
    have := hgrow (mem_Ici.2 le_rfl) (mem_Ici.2 ht₁0) ht₁0
    simp only [mul_zero, sub_zero] at this
    have hkey : G y₀ * η * t₁ = (a - x 0) + G y₀ * η := by
      rw [ht₁, mul_add, mul_div_cancel₀ _ (mul_pos hδ hη0).ne', mul_one]
    have := hfar t₁ ht₁0
    nlinarith [mul_pos hδ hη0]
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨t₀, ht₀, hxt₀⟩ := hclose ε hε
  refine ⟨t₀, fun t ht => ?_⟩
  have h1 := hmono (mem_Ici.2 ht₀) (mem_Ici.2 (ht₀.trans ht)) ht
  have h2 := hle t (ht₀.trans ht)
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

-- **Replicator dynamics with one sign change.** If `|G| ≤ 1`, `G` is continuous on `(0, 1)`,
-- positive on `(0, a)` and negative on `(a, 1)` for some `a ∈ [0, 1]`, every solution of
-- `x' = x (1 - x) G(x)` starting in `(0, 1)` approaches `a` monotonically and tends to it.
private theorem tendsto_of_replicator (hGb : ∀ y, |G y| ≤ 1) (hGc : ContinuousOn G (Ioo 0 1))
    {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hpos : ∀ y ∈ Ioo (0 : ℝ) 1, y < a → 0 < G y)
    (hneg : ∀ y ∈ Ioo (0 : ℝ) 1, a < y → G y < 0)
    (hx : IsIntegralCurveOn x (fun _ y => y * (1 - y) * G y) (Ici 0)) (hx0 : x 0 ∈ Ioo (0 : ℝ) 1) :
    (∀ t, 0 ≤ t → |x t - a| ≤ |x 0 - a|) ∧ Tendsto x atTop (𝓝 a) := by
  rcases le_or_gt (x 0) a with hxa | hxa
  · obtain ⟨hb, hlim⟩ := tendsto_of_replicator_le hGb hGc ⟨hx0.1.trans_le hxa, ha.2⟩ hpos hneg
      hx hx0 hxa
    refine ⟨fun t ht => ?_, hlim⟩
    have := hb t ht
    rw [abs_of_nonpos (by linarith [this.2]), abs_of_nonpos (by linarith)]
    linarith [this.1]
  · -- reflect `x ↦ 1 - x`
    set G' : ℝ → ℝ := fun y => -G (1 - y)
    have hG'b : ∀ y, |G' y| ≤ 1 := fun y => by simp only [G', abs_neg]; exact hGb _
    have hG'c : ContinuousOn G' (Ioo 0 1) := by
      refine (hGc.comp (f := fun y => 1 - y) (continuousOn_const.sub continuousOn_id)
        fun y hy => ?_).neg
      simp only [mem_Ioo]
      constructor <;> linarith [hy.1, hy.2]
    have hx' : IsIntegralCurveOn (fun t => 1 - x t) (fun _ y => y * (1 - y) * G' y) (Ici 0) := by
      intro t ht
      have := (hx t ht).const_sub 1
      convert this using 1
      simp only [G', sub_sub_cancel]
      ring
    have ha' : 1 - a ∈ Ioc (0 : ℝ) 1 := ⟨by linarith [hx0.2], by linarith [ha.1]⟩
    obtain ⟨hb, hlim⟩ := tendsto_of_replicator_le hG'b hG'c ha'
      (fun y hy hya => by
        simp only [G']
        have := hneg (1 - y) ⟨by linarith [hy.2], by linarith [hy.1]⟩ (by linarith)
        linarith)
      (fun y hy hya => by
        simp only [G']
        have := hpos (1 - y) ⟨by linarith [hy.2], by linarith [hy.1]⟩ (by linarith)
        linarith)
      hx' ⟨by linarith [hx0.2], by linarith [hx0.1]⟩ (by linarith)
    refine ⟨fun t ht => ?_, ?_⟩
    · have := hb t ht
      rw [abs_of_nonneg (by linarith [this.2]), abs_of_nonneg (by linarith)]
      linarith [this.1]
    · have := (tendsto_const_nhds (x := (1 : ℝ))).sub hlim
      simp only [sub_sub_cancel] at this
      exact this

private theorem isGloballyStable_of_replicator (hGb : ∀ y, |G y| ≤ 1)
    (hGc : ContinuousOn G (Ioo 0 1)) {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hpos : ∀ y ∈ Ioo (0 : ℝ) 1, y < a → 0 < G y) (hneg : ∀ y ∈ Ioo (0 : ℝ) 1, a < y → G y < 0) :
    IsGloballyStable (fun x => IsIntegralCurveOn x (fun _ y => y * (1 - y) * G y) (Ici 0)) a
      (Ioo 0 1) :=
  ⟨fun ε hε => ⟨ε, hε, fun _y hx hx0 hδ t ht =>
      ((tendsto_of_replicator hGb hGc ha hpos hneg hx hx0).1 t ht).trans_lt hδ⟩,
    fun _y hx hx0 => (tendsto_of_replicator hGb hGc ha hpos hneg hx hx0).2⟩

end Replicator

/-! ### Pairwise competition -/

-- **Pairwise competition.** If `R_r, R_m ≥ 1`, `R_r ≠ R_m` and one of them exceeds `1`, then
-- `log U_m - log U_r` decreases strictly in the mutant frequency on `(0, 1)`, and exactly one of
-- three cases holds: the mutant is fitter at every interior frequency and `f = 1` is globally
-- stable for the replicator equation; the resident is fitter at every interior frequency and
-- `f = 0` is globally stable; or the mutant is fitter below a unique interior frequency `f*`
-- and less fit above it, and `f*` is globally stable.
theorem pairwise_competition {α c Rm Rr : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hc : 0 < c)
    (hm : 1 ≤ Rm) (hr : 1 ≤ Rr) (hne : Rr ≠ Rm) (h1 : 1 < Rm ∨ 1 < Rr) :
    StrictAntiOn (fun f => log (strategyUtility α c Rm Rr f 0) -
      log (strategyUtility α c Rm Rr f 1)) (Ioo 0 1) ∧
    (((∀ f ∈ Ioo (0 : ℝ) 1, strategyUtility α c Rm Rr f 1 < strategyUtility α c Rm Rr f 0) ∧
        IsGloballyStable (fun x => IsIntegralCurveOn x (fun _ => replicatorField α c Rm Rr) (Ici 0))
          1 (Ioo 0 1)) ∨
      ((∀ f ∈ Ioo (0 : ℝ) 1, strategyUtility α c Rm Rr f 0 < strategyUtility α c Rm Rr f 1) ∧
        IsGloballyStable (fun x => IsIntegralCurveOn x (fun _ => replicatorField α c Rm Rr) (Ici 0))
          0 (Ioo 0 1)) ∨
      ∃ fs ∈ Ioo (0 : ℝ) 1,
        (∀ f ∈ Ioo 0 fs, strategyUtility α c Rm Rr f 1 < strategyUtility α c Rm Rr f 0) ∧
        strategyUtility α c Rm Rr fs 0 = strategyUtility α c Rm Rr fs 1 ∧
        (∀ f ∈ Ioo fs 1, strategyUtility α c Rm Rr f 0 < strategyUtility α c Rm Rr f 1) ∧
        IsGloballyStable (fun x => IsIntegralCurveOn x (fun _ => replicatorField α c Rm Rr) (Ici 0))
          fs (Ioo 0 1)) := by
  have hm0 : 0 < Rm := by linarith
  have hr0 : 0 < Rr := by linarith
  have hD := logUtility_diff_strictAntiOn hα0 hα1 hc hm hr hne
  refine ⟨hD, ?_⟩
  set U : ℝ → Fin 2 → ℝ := fun f i => strategyUtility α c Rm Rr f i with hU
  set G : ℝ → ℝ := fun y => U y 0 - U y 1 with hG
  have hUpos : ∀ f ∈ Ioo (0 : ℝ) 1, ∀ i, 0 < U f i := fun f hf i =>
    strategyUtility_pos hc hm0 hr0 ((endemicForce_pos_iff (strategyFractions_pos hf)
      (strategyR_pos hm0 hr0)).2 (one_lt_netReproductionNumber hf hm hr h1)) i
  -- the sign of `U_m - U_r` is the sign of `log U_m - log U_r`
  have hsign : ∀ f ∈ Ioo (0 : ℝ) 1, (U f 1 < U f 0 ↔ 0 < log (U f 0) - log (U f 1)) ∧
      (U f 0 < U f 1 ↔ log (U f 0) - log (U f 1) < 0) := fun f hf => by
    constructor
    · rw [sub_pos, log_lt_log_iff (hUpos f hf 1) (hUpos f hf 0)]
    · rw [sub_neg, log_lt_log_iff (hUpos f hf 0) (hUpos f hf 1)]
  have hGb : ∀ y, |G y| ≤ 1 := fun y => by
    have h0 := strategyUtility_mem_Icc hα0 hα1 hc hm0 hr0 y 0
    have h1' := strategyUtility_mem_Icc hα0 hα1 hc hm0 hr0 y 1
    simp only [G, U]
    rw [abs_le]
    constructor <;> linarith [h0.1, h0.2, h1'.1, h1'.2]
  have hGc : ContinuousOn G (Ioo 0 1) :=
    (continuousOn_strategyUtility hα0 hα1 hc hm0 hr0 0).sub
      (continuousOn_strategyUtility hα0 hα1 hc hm0 hr0 1)
  have hstable : ∀ a ∈ Icc (0 : ℝ) 1, (∀ y ∈ Ioo (0 : ℝ) 1, y < a → 0 < G y) →
      (∀ y ∈ Ioo (0 : ℝ) 1, a < y → G y < 0) →
      IsGloballyStable (fun x => IsIntegralCurveOn x (fun _ => replicatorField α c Rm Rr) (Ici 0))
        a (Ioo 0 1) := fun a ha hpos hneg =>
    isGloballyStable_of_replicator hGb hGc ha hpos hneg
  by_cases hA : ∀ f ∈ Ioo (0 : ℝ) 1, U f 1 < U f 0
  · refine Or.inl ⟨hA, hstable 1 ⟨zero_le_one, le_rfl⟩ (fun y hy _ => ?_)
      (fun y hy h => absurd hy.2 (not_lt.2 h.le))⟩
    have := hA y hy
    simp only [G]
    linarith
  by_cases hB : ∀ f ∈ Ioo (0 : ℝ) 1, U f 0 < U f 1
  · refine Or.inr (Or.inl ⟨hB, hstable 0 ⟨le_rfl, zero_le_one⟩
      (fun y hy h => absurd hy.1 (not_lt.2 h.le)) (fun y hy _ => ?_)⟩)
    have := hB y hy
    simp only [G]
    linarith
  push Not at hA hB
  obtain ⟨y₁, hy₁, hG₁⟩ := hA
  obtain ⟨y₂, hy₂, hG₂⟩ := hB
  -- a zero of `G`
  have hzero : ∃ fs ∈ Ioo (0 : ℝ) 1, G fs = 0 := by
    rcases eq_or_lt_of_le hG₁ with h | h
    · exact ⟨y₁, hy₁, by simp only [G]; linarith⟩
    rcases eq_or_lt_of_le hG₂ with h' | h'
    · exact ⟨y₂, hy₂, by simp only [G]; linarith⟩
    have hD₁ := ((hsign y₁ hy₁).2).1 h
    have hD₂ := ((hsign y₂ hy₂).1).1 h'
    have hlt : y₂ < y₁ := by
      by_contra! hle
      rcases eq_or_lt_of_le hle with heq | hlt'
      · rw [heq] at hD₁; linarith
      · have := hD hy₁ hy₂ hlt'
        simp only at this
        linarith
    have hGy₁ : G y₁ = U y₁ 0 - U y₁ 1 := rfl
    have hGy₂ : G y₂ = U y₂ 0 - U y₂ 1 := rfl
    obtain ⟨fs, hfs, hGfs⟩ := intermediate_value_Icc' hlt.le
      (hGc.mono (Icc_subset_Ioo hy₂.1 hy₁.2))
      (show (0 : ℝ) ∈ Icc (G y₁) (G y₂) from ⟨by linarith, by linarith⟩)
    exact ⟨fs, ⟨hy₂.1.trans_le hfs.1, hfs.2.trans_lt hy₁.2⟩, hGfs⟩
  obtain ⟨fs, hfs, hGfs⟩ := hzero
  have hDfs : log (U fs 0) - log (U fs 1) = 0 := by
    have : U fs 0 = U fs 1 := by simp only [G] at hGfs; linarith
    rw [this, sub_self]
  have hbelow : ∀ f ∈ Ioo 0 fs, U f 1 < U f 0 := fun f hf => by
    have hf' : f ∈ Ioo (0 : ℝ) 1 := ⟨hf.1, hf.2.trans hfs.2⟩
    refine ((hsign f hf').1).2 ?_
    have := hD hf' hfs hf.2
    simp only at this
    linarith
  have habove : ∀ f ∈ Ioo fs 1, U f 0 < U f 1 := fun f hf => by
    have hf' : f ∈ Ioo (0 : ℝ) 1 := ⟨hfs.1.trans hf.1, hf.2⟩
    refine ((hsign f hf').2).2 ?_
    have := hD hfs hf' hf.1
    simp only at this
    linarith
  refine Or.inr (Or.inr ⟨fs, hfs, hbelow, by simp only [G] at hGfs; linarith, habove,
    hstable fs ⟨hfs.1.le, hfs.2.le⟩ (fun y hy h => ?_) (fun y hy h => ?_)⟩)
  · have := hbelow y ⟨hy.1, h⟩
    simp only [G]
    linarith
  · have := habove y ⟨h, hy.2⟩
    simp only [G]
    linarith

/-! ### The page theorem -/

/-- **Social dilemma of sociality between a beneficial and a costly contagion.** Let `α ∈ (0, 1)`
be the weight of the good contagion in the Cobb–Douglas utility and `c > 0` the relative
transmissibility of the bad contagion.
1. (The model) The bad contagion's reproduction number `σ p_b / γ_b` is `c R` for the good
   contagion's `R = σ p_g / γ_g`, with `c = p_b γ_g / (p_g γ_b)`.
2. (Monomorphic prevalences) For a recovery rate `γ > 0` and a reproduction number `R > 0`, the
   prevalence `(1 - 1/R)_+` is globally stable for the SIS dynamics `I' = γ (R (1 - I) I - I)`,
   from every positive initial prevalence; for the bad contagion, take `c R`.
3. (Social optimum) `R_opt = max(1/c, 1/(1 - α))` is the unique maximizer of the monomorphic
   utility over positive reproduction numbers.
4. (Dimorphic competition) For a mutant frequency `f ∈ (0, 1)`, positive reproduction numbers
   `R_m`, `R_r` and a recovery rate `γ > 0`, with contacts mixing in proportion to contact rates,
   the net reproduction number is `R_net = (f R_m² + (1 - f) R_r²) / (f R_m + (1 - f) R_r)`, and
   `c R_net` for reproduction numbers `c R_m`, `c R_r`. If `R_net < 1`, every solution starting in
   `[0, 1]²` decays exponentially to the disease-free state. If `R_net > 1`, the endemic
   prevalences are a nonzero equilibrium, the only one in `[0, 1]²` other than `0`, and they
   attract every solution starting in `[0, 1]²` other than `0`.
5. (Pairwise competition) If `R_r, R_m ≥ 1`, `R_r ≠ R_m` and one of them exceeds `1`, then
   `log U_m(f) - log U_r(f)` is strictly decreasing on `(0, 1)`, and exactly one of the following
   holds for the replicator equation `f' = f (1 - f) (U_m(f) - U_r(f))`: the mutant is fitter at
   every interior frequency and `f = 1` is globally stable; the resident is fitter at every
   interior frequency and `f = 0` is globally stable; or the mutant is fitter below a unique
   interior frequency `f*` and less fit above it, and `f*` is globally stable. In particular no
   two states are both attracting.
6. (Evolutionarily stable sociality) With `R* = 1/c + α/(1 - α)`, for every resident `R_r > 1`
   the selection gradient is positive if `R_r < R*` and negative if `R_r > R*`; so `R*` is the
   unique singular strategy on `(1, ∞)` when `R* > 1`, and is convergence stable there, and
   sociality decreases on `(1, ∞)` when `R* ≤ 1`. If `R* > 1`, every mutant `R_m ≥ 0` other than
   `R*` has a strictly lower utility in a resident population at `R*`. So
   `R_ESS = max(1, R*)`.
7. (The ordering) `R_ESS > R_opt` if `c < 1`, `R_ESS = R_opt` if `c = 1`, and `R_ESS < R_opt` if
   `c > 1`.
8. (General utilities) Let `U(I, S)` have a derivative at `(1 - 1/R*, 1/(c R*))` with a positive
   partial derivative in `S` there, and let the monomorphic utility `R ↦ U(1 - 1/R, 1/(c R))`
   increase strictly before `R_opt` and decrease strictly after it, with a local maximum at
   `R_opt`. If `R* > 1` with `c R* > 1` is an ESS, that is, the mutant utility
   `R_m ↦ U(Î_m(R_m, R*), Ŝ_m(R_m, R*))` has a local maximum at `R_m = R*`, then `R* > R_opt` if
   `c < 1`, `R* = R_opt` if `c = 1` and `R* < R_opt` if `c > 1`.

Source's version: Proposition 1 compares the utilities at the endpoints `f = 0` and `f = 1`; when
a reproduction number is `1` both utilities vanish at that end, so the cases are stated here by
the sign of `U_m - U_r` at interior frequencies. The source's ESS is a local maximum of the
invasion fitness; here it is a global strict maximum. The source states its general result under
"assumptions guaranteeing a unique social optimum", such as strict concavity of `U`; here they are
the monotonicity of the monomorphic utility around `R_opt`.

Source: D. B. Cooney, D. H. Morris, S. A. Levin, D. I. Rubenstein and P. Romanczuk, "Social
dilemmas of sociality due to beneficial and costly contagion", PLoS Comput. Biol. 18(11) (2022),
e1010670: Eqs. (2)–(12) (items 1–4), Proposition 1 (item 5), Eqs. (14)–(27) (item 6), Table 1
(item 7) and the section "General utility function", Eqs. (29)–(36) (item 8); proofs in Sections
A.3, B.1 and B.3 of S1 Text. -/
theorem socialDilemma_sociality {α c : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hc : 0 < c) :
    (∀ σ pg pb γg γb : ℝ, pg ≠ 0 → γg ≠ 0 → γb ≠ 0 →
      reproductionNumber σ pb γb =
        relativeTransmissibility pg pb γg γb * reproductionNumber σ pg γg) ∧
    (∀ γ R : ℝ, 0 < γ → 0 < R →
      IsGloballyStable (fun I => IsIntegralCurveOn I (fun _ => sisField γ R) (Ici 0))
        (monomorphicPrevalence R) (Ioc 0 1)) ∧
    (∀ R : ℝ, 0 < R → R ≠ optimalSociality α c →
      monomorphicUtility α c R < monomorphicUtility α c (optimalSociality α c)) ∧
    (∀ γ f Rm Rr : ℝ, 0 < γ → f ∈ Ioo (0 : ℝ) 1 → 0 < Rm → 0 < Rr →
      netReproductionNumber (strategyFractions f) (strategyR Rm Rr) =
          (f * Rm ^ 2 + (1 - f) * Rr ^ 2) / (f * Rm + (1 - f) * Rr) ∧
        netReproductionNumber (strategyFractions f) (strategyR (c * Rm) (c * Rr)) =
          c * netReproductionNumber (strategyFractions f) (strategyR Rm Rr) ∧
        (netReproductionNumber (strategyFractions f) (strategyR Rm Rr) < 1 →
          ∀ I : ℝ → Fin 2 → ℝ, IsSolution γ (strategyFractions f) (strategyR Rm Rr) I →
            (∀ i, I 0 i ∈ Icc (0 : ℝ) 1) → ∀ t, 0 ≤ t → ∀ i, 0 ≤ I t i ∧
              I t i ≤ (I 0 i + strategyR Rm Rr i *
                  forceOfInfection (strategyFractions f) (strategyR Rm Rr) (I 0) /
                  netReproductionNumber (strategyFractions f) (strategyR Rm Rr)) *
                exp (-(γ * (1 - netReproductionNumber (strategyFractions f) (strategyR Rm Rr))) *
                  t)) ∧
        (1 < netReproductionNumber (strategyFractions f) (strategyR Rm Rr) →
          endemicPrevalence (strategyFractions f) (strategyR Rm Rr) ≠ 0 ∧
          field γ (strategyFractions f) (strategyR Rm Rr)
            (endemicPrevalence (strategyFractions f) (strategyR Rm Rr)) = 0 ∧
          (∀ J : Fin 2 → ℝ, (∀ i, J i ∈ Icc (0 : ℝ) 1) →
            field γ (strategyFractions f) (strategyR Rm Rr) J = 0 →
              J = 0 ∨ J = endemicPrevalence (strategyFractions f) (strategyR Rm Rr)) ∧
          ∀ I : ℝ → Fin 2 → ℝ, IsSolution γ (strategyFractions f) (strategyR Rm Rr) I →
            (∀ i, I 0 i ∈ Icc (0 : ℝ) 1) → I 0 ≠ 0 →
              Tendsto I atTop (𝓝 (endemicPrevalence (strategyFractions f) (strategyR Rm Rr))))) ∧
    (∀ Rm Rr : ℝ, 1 ≤ Rm → 1 ≤ Rr → Rr ≠ Rm → (1 < Rm ∨ 1 < Rr) →
      StrictAntiOn (fun f => log (strategyUtility α c Rm Rr f 0) -
        log (strategyUtility α c Rm Rr f 1)) (Ioo 0 1) ∧
      (((∀ f ∈ Ioo (0 : ℝ) 1, strategyUtility α c Rm Rr f 1 < strategyUtility α c Rm Rr f 0) ∧
          IsGloballyStable
            (fun x => IsIntegralCurveOn x (fun _ => replicatorField α c Rm Rr) (Ici 0)) 1
            (Ioo 0 1)) ∨
        ((∀ f ∈ Ioo (0 : ℝ) 1, strategyUtility α c Rm Rr f 0 < strategyUtility α c Rm Rr f 1) ∧
          IsGloballyStable
            (fun x => IsIntegralCurveOn x (fun _ => replicatorField α c Rm Rr) (Ici 0)) 0
            (Ioo 0 1)) ∨
        ∃ fs ∈ Ioo (0 : ℝ) 1,
          (∀ f ∈ Ioo 0 fs, strategyUtility α c Rm Rr f 1 < strategyUtility α c Rm Rr f 0) ∧
          strategyUtility α c Rm Rr fs 0 = strategyUtility α c Rm Rr fs 1 ∧
          (∀ f ∈ Ioo fs 1, strategyUtility α c Rm Rr f 0 < strategyUtility α c Rm Rr f 1) ∧
          IsGloballyStable
            (fun x => IsIntegralCurveOn x (fun _ => replicatorField α c Rm Rr) (Ici 0)) fs
            (Ioo 0 1))) ∧
    (∀ Rr : ℝ, 1 < Rr → (0 < selectionGradient α c Rr ↔ Rr < 1 / c + α / (1 - α)) ∧
      (selectionGradient α c Rr < 0 ↔ 1 / c + α / (1 - α) < Rr)) ∧
    (1 < 1 / c + α / (1 - α) → ∀ Rm : ℝ, 0 ≤ Rm → Rm ≠ 1 / c + α / (1 - α) →
      rareMutantUtility α c Rm (1 / c + α / (1 - α)) <
        rareMutantUtility α c (1 / c + α / (1 - α)) (1 / c + α / (1 - α))) ∧
    essSociality α c = max 1 (1 / c + α / (1 - α)) ∧
    (c < 1 → optimalSociality α c < essSociality α c) ∧
    (c = 1 → essSociality α c = optimalSociality α c) ∧
    (1 < c → essSociality α c < optimalSociality α c) ∧
    (∀ (U : ℝ × ℝ → ℝ) (DU : ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ)) (Ropt Rs : ℝ), 1 < Rs → 1 < c * Rs →
      HasFDerivAt U (DU (1 - 1 / Rs, 1 / (c * Rs))) (1 - 1 / Rs, 1 / (c * Rs)) →
      0 < DU (1 - 1 / Rs, 1 / (c * Rs)) (0, 1) →
      (∀ R ∈ Ioo (max 1 (1 / c)) Ropt, 0 < deriv (generalMonomorphicUtility U c) R) →
      (∀ R ∈ Ioi Ropt, deriv (generalMonomorphicUtility U c) R < 0) →
      IsLocalMax (generalMonomorphicUtility U c) Ropt →
      IsLocalMax (fun Rm => generalMutantUtility U c Rm Rs) Rs →
        (c < 1 → Ropt < Rs) ∧ (c = 1 → Rs = Ropt) ∧ (1 < c → Rs < Ropt)) := by
  refine ⟨fun σ pg pb γg γb hpg hγg hγb => reproductionNumber_bad hpg hγg hγb,
    fun γ R hγ hR => isGloballyStable_monomorphicPrevalence hγ hR,
    fun R hR hne => monomorphicUtility_lt_optimalSociality hα0 hα1 hc hR hne,
    fun γ f Rm Rr hγ hf hm hr => ?_,
    fun Rm Rr hm hr hne h1 => pairwise_competition hα0 hα1 hc hm hr hne h1,
    fun Rr hRr => ⟨selectionGradient_pos_iff hα0 hα1 hc hRr,
      selectionGradient_neg_iff hα0 hα1 hc hRr⟩,
    fun hs Rm hRm hne => rareMutantUtility_lt hα0 hα1 hc hs hRm hne, rfl,
    fun hc1 => optimalSociality_lt_essSociality hα0 hα1 hc hc1,
    fun hc1 => by subst hc1; exact essSociality_eq_optimalSociality hα0 hα1,
    fun hc1 => essSociality_lt_optimalSociality hα0 hα1 hc1,
    fun U DU Ropt Rs hRs hcR hU hS hinc hdec hopt hmax => ⟨fun hc1 => ?_, fun hc1 => ?_,
      fun hc1 => lt_of_isLocalMax_of_one_lt hc1 hRs hU hS hdec hmax hopt⟩⟩
  · have hq := strategyFractions_pos hf
    have hR := strategyR_pos hm hr
    refine ⟨netReproductionNumber_strategy f Rm Rr,
      netReproductionNumber_strategy_mul hc.ne' f Rm Rr,
      fun h1 I hI h0 t ht i => exp_bound_of_netReproductionNumber_lt_one hγ hq hR h1 hI h0 ht i,
      fun h1 => ⟨fun h0 => ?_, field_endemicPrevalence hq hR γ,
        fun J hJ hJ0 => eq_endemicPrevalence_of_field_eq_zero hq hR hγ hJ hJ0,
        fun I hI h0 hne => tendsto_endemicPrevalence hγ hq hR h1 hI h0 hne⟩⟩
    have := endemicPrevalence_pos hq hR h1 0
    rw [h0] at this
    exact lt_irrefl 0 this
  · exact lt_of_isLocalMax_of_lt_one hc hc1 hRs hcR hU hS hinc hmax (Or.inl hopt)
  · subst hc1
    exact eq_of_isLocalMax_of_eq_one hRs hU (fun R hR => hinc R ⟨by simpa using hR.1, hR.2⟩)
      hdec hmax

end Domains.Biology.Epidemiology.CoupledContagionSociality
