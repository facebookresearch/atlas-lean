/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.CoupledContagionSociality.Basic
public import Domains.Biology.Epidemiology.ProportionateMixingSIS
import MathlibExt.Analysis.ODE.ReplicatorSignChange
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
open MathlibExt.Analysis.ODE (isGloballyStable_of_replicator)

/-! ### The dimorphic model -/

-- The weights `(f, 1 - f)` of mutants and residents.
def strategyFractions (f : ℝ) : Fin 2 → ℝ := ![f, 1 - f]

-- The reproduction numbers `(R_m, R_r)` of mutants and residents.
def strategyR (Rm Rr : ℝ) : Fin 2 → ℝ := ![Rm, Rr]

/-- **Dimorphic prevalence of the good contagion.** The endemic prevalences under proportionate
mixing (`endemicPrevalence`) of mutants (`i = 0`) and residents (`i = 1`), for the weights
`(f, 1 - f)` and the good-contagion reproduction numbers `(R_m, R_r)`.

Source: introduced here, for the equilibrium prevalences `Î^(g)_m, Î^(g)_r` of the good contagion
of D. B. Cooney, D. H. Morris, S. A. Levin, D. I. Rubenstein and P. Romanczuk, "Social dilemmas of
sociality due to beneficial and costly contagion", PLoS Comput. Biol. 18(11) (2022), e1010670,
after Eq. (10), which is stated there for a mutant frequency `f ∈ [0, 1]` and nonnegative
reproduction numbers. -/
noncomputable def goodPrevalence (Rm Rr f : ℝ) (i : Fin 2) : ℝ :=
  endemicPrevalence (strategyFractions f) (strategyR Rm Rr) i

/-- **Dimorphic prevalence of the bad contagion.** The endemic prevalences under proportionate
mixing (`endemicPrevalence`) of mutants (`i = 0`) and residents (`i = 1`), for the weights
`(f, 1 - f)` and the bad-contagion reproduction numbers `(c R_m, c R_r)`.

Source: introduced here, for the equilibrium prevalences `Î^(b)_m, Î^(b)_r` of the bad contagion
of D. B. Cooney, D. H. Morris, S. A. Levin, D. I. Rubenstein and P. Romanczuk, "Social dilemmas of
sociality due to beneficial and costly contagion", PLoS Comput. Biol. 18(11) (2022), e1010670,
after Eq. (10), which is stated there for a mutant frequency `f ∈ [0, 1]`, nonnegative reproduction
numbers and `c > 0`. -/
noncomputable def badPrevalence (c Rm Rr f : ℝ) (i : Fin 2) : ℝ :=
  endemicPrevalence (strategyFractions f) (strategyR (c * Rm) (c * Rr)) i

/-- **Utility of a strategy in a dimorphic population.** The Cobb–Douglas utility
`U_i(f) = (Î^(g)_i)^α (1 - Î^(b)_i)^{1 - α}` of mutants (`i = 0`) and residents (`i = 1`), with
the dimorphic prevalences for the weights `(f, 1 - f)`.

Source: introduced here, for the utilities `U_m(f), U_r(f)` of D. B. Cooney, D. H. Morris,
S. A. Levin, D. I. Rubenstein and P. Romanczuk, "Social dilemmas of sociality due to beneficial and
costly contagion", PLoS Comput. Biol. 18(11) (2022), e1010670, Eq. (11), which is stated there for
a mutant frequency `f ∈ [0, 1]`. -/
noncomputable def strategyUtility (α c Rm Rr f : ℝ) (i : Fin 2) : ℝ :=
  cobbDouglasUtility α (goodPrevalence Rm Rr f i) (1 - badPrevalence c Rm Rr f i)

/-- **Replicator equation for sociality.** The field `f ↦ f (1 - f) (U_m(f) - U_r(f))`.

Source: introduced here, for the replicator equation of D. B. Cooney, D. H. Morris, S. A. Levin,
D. I. Rubenstein and P. Romanczuk, "Social dilemmas of sociality due to beneficial and costly
contagion", PLoS Comput. Biol. 18(11) (2022), e1010670, Eq. (12), which is stated there for the
mutant frequency `f ∈ [0, 1]`. -/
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
   partial derivative in `S` there. Where both contagions spread, `R > max(1, 1/c)`, the
   monomorphic utility is `R ↦ U(1 - 1/R, 1/(c R))`; let this function have a positive derivative
   on `(max(1, 1/c), R_opt)` and a negative one on `(R_opt, ∞)`, with a local maximum at `R_opt`
   or, for `c < 1`, with `R_opt ≤ max(1, 1/c)`, the threshold below which the bad contagion dies
   out. If `R* > 1` with `c R* > 1` is an ESS, that is, the mutant utility
   `R_m ↦ U(Î_m(R_m, R*), Ŝ_m(R_m, R*))` has a local maximum at `R_m = R*`, then `R* > R_opt` if
   `c < 1`, `R* = R_opt` if `c = 1` and `R* < R_opt` if `c > 1`.

Source's version: Proposition 1 compares the utilities at the endpoints `f = 0` and `f = 1`; they
tie at an end when a reproduction number is `1`, and on a curve of `(R_m, R_r)` with both above
`1`, so the cases are stated here by the sign of `U_m - U_r` at interior frequencies. The source's
ESS is a local maximum of the invasion fitness; here it is a global strict maximum. The source
states its general result for `U` with continuous partial derivatives `∂U/∂I > 0` and
`∂U/∂S > 0`, under "assumptions guaranteeing a unique social optimum", such as strict concavity
of `U`, and derives `c R* > 1` from `∂U/∂I > 0`; here `U` is differentiable at the ESS with
`∂U/∂S > 0` there, `c R* > 1` is assumed, and the assumptions on the optimum are the monotonicity
of the monomorphic utility around `R_opt`.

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
      (IsLocalMax (generalMonomorphicUtility U c) Ropt ∨ (c < 1 ∧ Ropt ≤ max 1 (1 / c))) →
      IsLocalMax (fun Rm => generalMutantUtility U c Rm Rs) Rs →
        (c < 1 → Ropt < Rs) ∧ (c = 1 → Rs = Ropt) ∧ (1 < c → Rs < Ropt)) := by
  refine ⟨fun σ pg pb γg γb hpg hγg hγb => reproductionNumber_bad hpg hγg hγb,
    fun γ R hγ hR => isGloballyStable_monomorphicPrevalence hγ hR,
    fun R hR hne => monomorphicUtility_lt_of_ne_optimalSociality hα0 hα1 hc hR hne,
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
        fun J hJ hJ0 => eq_zero_or_eq_endemicPrevalence_of_field_eq_zero hq hR hγ hJ hJ0,
        fun I hI h0 hne => tendsto_endemicPrevalence hγ hq hR h1 hI h0 hne⟩⟩
    have := endemicPrevalence_pos hq hR h1 0
    rw [h0] at this
    exact lt_irrefl 0 this
  · exact lt_of_isLocalMax_of_lt_one hc hc1 hRs hcR hU hS hinc hmax (hopt.imp id And.right)
  · subst hc1
    exact eq_of_isLocalMax_of_eq_one hRs hU (fun R hR => hinc R ⟨by simpa using hR.1, hR.2⟩)
      hdec hmax

end Domains.Biology.Epidemiology.CoupledContagionSociality
