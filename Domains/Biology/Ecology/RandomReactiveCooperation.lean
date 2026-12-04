/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.ReactiveDonationGame
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Mean cooperation of random reactive strategies

A reactive strategy `(p, q) ∈ [0, 1]²` cooperates with probability `p` after the co-player
cooperated and `q` after it defected. For two reactive strategies in the repeated donation game,
a real `c` is the long-run probability that the first cooperates against the second when player
1's probability of cooperating converges to `c` from every initial outcome law. By the
cooperation-rate theorem of `Domains.Biology.Ecology.ReactiveDonationGame`, this holds with
`c = (q₁ + ρ₁ q₂) / (1 - ρ₁ ρ₂)` whenever `|ρ₁ ρ₂| < 1`, where `ρᵢ = pᵢ - qᵢ`.

For two independent strategies drawn uniformly from the unit square, the expected long-run
cooperation probability is `1/2`, whatever values are used on the null set of pairs without a
long-run probability. In a population of `N ≥ 2` players whose updates are mutations only
(mutation probability `u = 1`), the only stationary law of the strategies is the one under which
the players hold independent uniform strategies, and under it the expected average of the
pairwise cooperation probabilities is `1/2`.

## Main definitions

* `HasLongRunCooperation s₁ s₂ c`: `c` is the long-run probability that the reactive strategy
  `s₁` cooperates against `s₂`.
* `populationUpdate u κ ν`: the law of the players' strategies after one update with mutation
  probability `u` and imitation kernel `κ`, from the law `ν`.
* `populationCooperation C x`: the average of `C (x i) (x j)` over ordered pairs of distinct
  players.

## Main results

* `random_reactive_cooperation_eq_half`: the expected long-run cooperation probability of two
  independent uniform reactive strategies is `1/2`, and so is the expected average cooperation
  rate of a population at the stationary law of the update with mutation probability `1`.

## Implementation notes

The proof follows the source: the involution `(p, q) ↦ (1 - q, 1 - p)` preserves the uniform law
and the reactivity `p - q`, and maps the closed form `C` to `1 - C` whenever `ρ₁ ρ₂ ≠ 1`. The
pairs with `|ρ₁ ρ₂| = 1` have `p₁ ∈ {0, 1}`, so they form a null set. Players `i ≠ j` of a
population drawn from the product law are independent, which reduces the population average to
the two-player identity. A law fixed by the mutation update agrees with the product law on every
cylinder `{x | ∀ k ∈ B, x k ∈ A k}`, by induction on the size of `B`.

Supporting public results: `HasLongRunCooperation.unique` (a long-run probability is unique) and
`hasLongRunCooperation_of_abs_mul_lt_one` (the closed form when `|ρ₁ ρ₂| < 1`, from
`ReactiveDonationGame.tendsto_reactive_cooperation_and_payoff_of_abs_mul_lt_one`).

## References

* Josef Tkadlec, Christian Hilbe, and Martin A. Nowak, "Mutation enhances cooperation in direct
  reciprocity", Proc. Natl. Acad. Sci. USA 120 (2023), e2221080120: main text, "Model Framework"
  and Materials and Methods, "Case u = 1 (No Selection)"; SI Appendix, Supplementary Note 2,
  Lemma 1, Theorem 1 and Lemma 2. https://doi.org/10.1073/pnas.2221080120
-/

public section

universe v

namespace Domains.Biology.Ecology.RandomReactiveCooperation

open Filter Matrix MeasureTheory ProbabilityTheory Topology unitInterval
open scoped ENNReal
open WantedExt.Biology.Ecology.ZeroDeterminantStrategyWanted

/-- **Long-run cooperation probability between reactive strategies.** Player 1 uses the reactive
strategy `s₁ = (p₁, q₁)` and player 2 uses `s₂ = (p₂, q₂)`, both in `[0, 1]²`: each cooperates
with probability `p` after the co-player cooperated and with probability `q` after the co-player
defected, that is, with the memory-one vectors `(p, q, p, q)`. They move simultaneously in the
repeated donation game; from an initial law `v₀` on the outcomes `CC, CD, DC, DD` (player 1's move
first), the outcome law at round `t` is `v₀ ᵥ* M ^ t` with
`M = markovMatrix (p₁, q₁, p₁, q₁) (p₂, q₂, p₂, q₂)`. The real `c` is the long-run probability
that `s₁` cooperates against `s₂` when, from every initial law `v₀`, player 1's probability of
cooperating at round `t`, the weight of `CC` and `CD`, tends to `c` as `t → ∞`.

Source: the cooperation rate `C(S, S')` of a reactive strategy against another in Tkadlec, Hilbe
and Nowak (2023), main text, "Model Framework", and SI Appendix, Supplementary Note 2, "Formula
for the cooperation rate". Reading it as a limit from every initial law, as in
`ReactiveDonationGame.tendsto_reactive_cooperation_and_payoff_of_abs_mul_lt_one`, is a choice made
here. -/
@[expose] def HasLongRunCooperation (s₁ s₂ : I × I) (c : ℝ) : Prop :=
  ∀ v₀ : Convexity.StdSimplex ℝ (Fin 4),
    let M := markovMatrix ![(s₁.1 : ℝ), s₁.2, s₁.1, s₁.2] ![(s₂.1 : ℝ), s₂.2, s₂.1, s₂.2]
    let v (t : ℕ) := v₀.weights ᵥ* M ^ t
    Tendsto (fun t => v t 0 + v t 1) atTop (𝓝 c)

-- A pair of reactive strategies has at most one long-run cooperation probability.
theorem HasLongRunCooperation.unique {s₁ s₂ : I × I} {c c' : ℝ}
    (h : HasLongRunCooperation s₁ s₂ c) (h' : HasLongRunCooperation s₁ s₂ c') : c = c' :=
  tendsto_nhds_unique (h default) (h' default)

-- For `|ρ₁ ρ₂| < 1`, the long-run cooperation probability is `(q₁ + ρ₁ q₂) / (1 - ρ₁ ρ₂)`.
theorem hasLongRunCooperation_of_abs_mul_lt_one {s₁ s₂ : I × I}
    (h : |((s₁.1 : ℝ) - s₁.2) * ((s₂.1 : ℝ) - s₂.2)| < 1) :
    HasLongRunCooperation s₁ s₂
      ((s₁.2 + ((s₁.1 : ℝ) - s₁.2) * s₂.2) / (1 - ((s₁.1 : ℝ) - s₁.2) * ((s₂.1 : ℝ) - s₂.2))) :=
  fun v₀ => ((ReactiveDonationGame.tendsto_reactive_cooperation_and_payoff_of_abs_mul_lt_one
    s₁.1 s₁.2 s₂.1 s₂.2 (b := 2) (c := 1) one_pos one_lt_two h).1 v₀).1

section Expectation

-- The reactivity `p - q` of a reactive strategy `(p, q)`.
private def reactivity (s : I × I) : ℝ := s.1 - s.2

-- The closed form `(q₁ + ρ₁ q₂) / (1 - ρ₁ ρ₂)`, which is `0` when `ρ₁ ρ₂ = 1` (`x / 0 = 0`).
private noncomputable def coopFormula (s₁ s₂ : I × I) : ℝ :=
  (s₁.2 + reactivity s₁ * s₂.2) / (1 - reactivity s₁ * reactivity s₂)

-- Exchanging the two actions: `(p, q) ↦ (1 - q, 1 - p)`.
private def swapActions (s : I × I) : I × I := (σ s.2, σ s.1)

-- `|p - q| ≤ 1` for every reactive strategy `(p, q)`.
private theorem abs_reactivity_le_one (s : I × I) : |reactivity s| ≤ 1 := by
  rw [abs_le]
  constructor <;> simp only [reactivity] <;>
    linarith [unitInterval.nonneg s.1, unitInterval.le_one s.1, unitInterval.nonneg s.2,
      unitInterval.le_one s.2]

-- Exchanging the actions keeps the reactivity.
private theorem reactivity_swapActions (s : I × I) :
    reactivity (swapActions s) = reactivity s := by
  simp only [reactivity, swapActions, coe_symm_eq]
  ring

-- Exchanging the actions of both strategies maps the closed form to `1 -` it, if `ρ₁ ρ₂ ≠ 1`.
private theorem coopFormula_swapActions (s₁ s₂ : I × I)
    (h : 1 - reactivity s₁ * reactivity s₂ ≠ 0) :
    coopFormula (swapActions s₁) (swapActions s₂) = 1 - coopFormula s₁ s₂ := by
  rw [coopFormula, coopFormula, reactivity_swapActions, reactivity_swapActions]
  field_simp
  simp only [swapActions, reactivity, coe_symm_eq]
  ring

-- The closed form lies in `[0, 1]` for all pairs of reactive strategies.
private theorem coopFormula_mem_Icc (s₁ s₂ : I × I) :
    coopFormula s₁ s₂ ∈ Set.Icc (0 : ℝ) 1 := by
  have hp₁ := unitInterval.le_one s₁.1
  have hq₁ := unitInterval.le_one s₁.2
  have hp₂ := unitInterval.le_one s₂.1
  have hn : 0 ≤ (s₁.2 : ℝ) + reactivity s₁ * s₂.2 := by
    have : (s₁.2 : ℝ) + reactivity s₁ * s₂.2 = s₁.2 * (1 - s₂.2) + s₁.1 * s₂.2 := by
      simp only [reactivity]
      ring
    rw [this]
    have := unitInterval.le_one s₂.2
    have := unitInterval.nonneg s₁.1
    have := unitInterval.nonneg s₁.2
    have := unitInterval.nonneg s₂.2
    apply add_nonneg <;> apply mul_nonneg <;> linarith
  have hnd : (s₁.2 : ℝ) + reactivity s₁ * s₂.2 ≤ 1 - reactivity s₁ * reactivity s₂ := by
    have : 1 - reactivity s₁ * reactivity s₂ - ((s₁.2 : ℝ) + reactivity s₁ * s₂.2) =
        (1 - s₁.2) * (1 - s₂.1) + s₂.1 * (1 - s₁.1) := by
      simp only [reactivity]
      ring
    have h0 : 0 ≤ (1 - (s₁.2 : ℝ)) * (1 - s₂.1) + s₂.1 * (1 - s₁.1) := by
      have := unitInterval.nonneg s₂.1
      apply add_nonneg <;> apply mul_nonneg <;> linarith
    linarith
  rcases (hn.trans hnd).eq_or_lt with hd | hd
  · rw [coopFormula, ← hd, div_zero]
    exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨div_nonneg hn hd.le, (div_le_one hd).2 hnd⟩

-- The closed form is measurable on pairs of strategies.
private theorem measurable_coopFormula :
    Measurable fun x : (I × I) × (I × I) => coopFormula x.1 x.2 := by
  unfold coopFormula reactivity
  fun_prop

-- Almost every pair of strategies has `|ρ₁ ρ₂| < 1`: the other pairs have `p₁ ∈ {0, 1}`.
private theorem ae_abs_mul_lt_one :
    ∀ᵐ x : (I × I) × (I × I), |reactivity x.1 * reactivity x.2| < 1 := by
  have hfst : MeasurePreserving (fun x : (I × I) × (I × I) => x.1.1) volume volume :=
    measurePreserving_fst.comp measurePreserving_fst
  filter_upwards [hfst.quasiMeasurePreserving.ae (Measure.ae_ne volume 0),
    hfst.quasiMeasurePreserving.ae (Measure.ae_ne volume 1)] with x h₀ h₁
  have h₀' : (0 : ℝ) < x.1.1 :=
    lt_of_le_of_ne (unitInterval.nonneg _) fun h => h₀ (Subtype.ext h.symm)
  have h₁' : (x.1.1 : ℝ) < 1 :=
    lt_of_le_of_ne (unitInterval.le_one _) fun h => h₁ (Subtype.ext h)
  have hρ : |reactivity x.1| < 1 := by
    rw [abs_lt]
    constructor <;> simp only [reactivity] <;>
      linarith [unitInterval.nonneg x.1.2, unitInterval.le_one x.1.2]
  rw [abs_mul]
  calc |reactivity x.1| * |reactivity x.2| ≤ |reactivity x.1| * 1 :=
        mul_le_mul_of_nonneg_left (abs_reactivity_le_one _) (abs_nonneg _)
    _ < 1 := by rwa [mul_one]

-- Exchanging the actions preserves the uniform law on the unit square.
private theorem measurePreserving_swapActions :
    MeasurePreserving swapActions (volume : Measure (I × I)) volume :=
  (measurePreserving_symm.prod measurePreserving_symm).comp Measure.measurePreserving_swap

-- Exchanging the actions twice gives back the strategy.
private theorem involutive_swapActions : Function.Involutive swapActions := fun s => by
  simp [swapActions]

-- For every version `C` of the long-run probability, its integral over the uniform law of pairs
-- of strategies is `1/2`, and `C` is integrable there.
private theorem integrable_and_integral_eq_half {C : I × I → I × I → ℝ}
    (hC : ∀ s₁ s₂ c, HasLongRunCooperation s₁ s₂ c → C s₁ s₂ = c) :
    Integrable (fun x : (I × I) × (I × I) => C x.1 x.2) ∧
      ∫ x : (I × I) × (I × I), C x.1 x.2 = 1 / 2 := by
  set F : (I × I) × (I × I) → ℝ := fun x => coopFormula x.1 x.2
  have hCF : (fun x : (I × I) × (I × I) => C x.1 x.2) =ᵐ[volume] F := by
    filter_upwards [ae_abs_mul_lt_one] with x hx
    exact hC _ _ _ (hasLongRunCooperation_of_abs_mul_lt_one hx)
  have hFint : Integrable F :=
    Integrable.of_mem_Icc 0 1 measurable_coopFormula.aemeasurable
      (ae_of_all _ fun x => coopFormula_mem_Icc _ _)
  refine ⟨hFint.congr hCF.symm, ?_⟩
  rw [integral_congr_ae hCF]
  let Φ : (I × I) × (I × I) → (I × I) × (I × I) := Prod.map swapActions swapActions
  have hΦm : Measurable Φ := measurePreserving_swapActions.measurable.prodMap
    measurePreserving_swapActions.measurable
  let e : (I × I) × (I × I) ≃ᵐ (I × I) × (I × I) :=
    MeasurableEquiv.ofInvolutive Φ
      (fun x => Prod.ext (involutive_swapActions x.1) (involutive_swapActions x.2)) hΦm
  have he : MeasurePreserving e volume volume :=
    measurePreserving_swapActions.prod measurePreserving_swapActions
  have hΦ : ∫ x, F (e x) = ∫ x, F x := he.integral_comp' F
  have hFΦ : (fun x => F (e x)) =ᵐ[volume] fun x => 1 - F x := by
    filter_upwards [ae_abs_mul_lt_one] with x hx
    have hd : 1 - reactivity x.1 * reactivity x.2 ≠ 0 := by
      have := (abs_lt.mp hx).2
      linarith
    exact coopFormula_swapActions _ _ hd
  have hflip : ∫ x, F (e x) = 1 - ∫ x, F x := by
    rw [integral_congr_ae hFΦ, integral_sub (integrable_const 1) hFint]
    simp
  linarith

-- The same for independent random strategies, each with the uniform law.
private theorem integrable_and_integral_comp_eq_half {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {S₁ S₂ : Ω → I × I}
    (h₁ : HasLaw S₁ volume P) (h₂ : HasLaw S₂ volume P) (h₁₂ : IndepFun S₁ S₂ P)
    {C : I × I → I × I → ℝ} (hC : ∀ s₁ s₂ c, HasLongRunCooperation s₁ s₂ c → C s₁ s₂ = c) :
    Integrable (fun ω => C (S₁ ω) (S₂ ω)) P ∧ P[fun ω => C (S₁ ω) (S₂ ω)] = 1 / 2 := by
  have := h₁.isProbabilityMeasure
  have hpair : HasLaw (fun ω => (S₁ ω, S₂ ω)) volume P := by
    refine ⟨h₁.aemeasurable.prodMk h₂.aemeasurable, ?_⟩
    rw [(indepFun_iff_map_prod_eq_prod_map_map h₁.aemeasurable h₂.aemeasurable).1 h₁₂,
      h₁.map_eq, h₂.map_eq]
    rfl
  obtain ⟨hint, hval⟩ := integrable_and_integral_eq_half hC
  refine ⟨hpair.integrable_comp hint, ?_⟩
  rw [← hval]
  exact hpair.integral_comp hint.aestronglyMeasurable

end Expectation

section Resample

variable {S : Type*} [MeasurableSpace S] {N : ℕ}

-- The law of `Function.update x i y` for independent `x ∼ ν` and `y ∼ μ` (any measures).
private noncomputable def resample (μ : Measure S) (i : Fin N) (ν : Measure (Fin N → S)) :
    Measure (Fin N → S) :=
  (ν.prod μ).map fun x => Function.update x.1 i x.2

-- For an s-finite `ν` and a probability measure `μ`, the resampled law of a cylinder set.
private theorem resample_apply_pi (μ : Measure S) [IsProbabilityMeasure μ]
    (ν : Measure (Fin N → S)) [SFinite ν] (i : Fin N) (B : Finset (Fin N))
    {A : Fin N → Set S} (hA : ∀ k, MeasurableSet (A k)) :
    resample μ i ν ((B : Set (Fin N)).pi A) =
      if i ∈ B then ν (((B.erase i : Finset (Fin N)) : Set (Fin N)).pi A) * μ (A i)
      else ν ((B : Set (Fin N)).pi A) := by
  rw [resample, Measure.map_apply measurable_update'
    (MeasurableSet.pi B.countable_toSet fun k _ => hA k)]
  split_ifs with hi
  · have hpre : (fun x : (Fin N → S) × S => Function.update x.1 i x.2) ⁻¹'
        ((B : Set (Fin N)).pi A) =
          (((B.erase i : Finset (Fin N)) : Set (Fin N)).pi A) ×ˢ A i := by
      ext ⟨x, y⟩
      simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, Finset.mem_erase]
      constructor
      · intro h
        refine ⟨fun k hk => ?_, ?_⟩
        · simpa [Function.update_of_ne hk.1] using h k hk.2
        · simpa using h i hi
      · rintro ⟨h₁, h₂⟩ k hk
        by_cases hki : k = i
        · subst hki
          simpa using h₂
        · simpa [Function.update_of_ne hki] using h₁ k ⟨hki, hk⟩
    rw [hpre, Measure.prod_prod]
  · have hpre : (fun x : (Fin N → S) × S => Function.update x.1 i x.2) ⁻¹'
        ((B : Set (Fin N)).pi A) = ((B : Set (Fin N)).pi A) ×ˢ Set.univ := by
      ext ⟨x, y⟩
      simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, Set.mem_univ,
        and_true]
      refine forall₂_congr fun k hk => ?_
      rw [Function.update_of_ne (ne_of_mem_of_not_mem hk hi)]
    rw [hpre, Measure.prod_prod, measure_univ, mul_one]

-- For a probability measure `μ`, resampling coordinate `i` preserves the product law `μ^N`.
private theorem resample_pi (μ : Measure S) [IsProbabilityMeasure μ] (i : Fin N) :
    resample μ i (Measure.pi fun _ => μ) = Measure.pi fun _ => μ := by
  refine (Measure.pi_eq fun A hA => ?_).symm
  have h := resample_apply_pi μ (Measure.pi fun _ => μ) i Finset.univ hA
  rw [Finset.coe_univ, ite_eq_left (Finset.mem_univ i), Measure.pi_pi_finset] at h
  rw [h, Finset.prod_erase_mul _ _ (Finset.mem_univ i)]

-- If a probability law `ν` on `S^N`, `N ≠ 0`, is fixed by resampling a uniformly chosen
-- coordinate from a probability measure `μ`, then `ν = μ^N`.
private theorem eq_pi_of_sum_resample (μ : Measure S) [IsProbabilityMeasure μ] (hN : N ≠ 0)
    (ν : Measure (Fin N → S)) [IsProbabilityMeasure ν]
    (h : ∑ i, (N : ℝ≥0∞)⁻¹ • resample μ i ν = ν) : ν = Measure.pi fun _ => μ := by
  refine (Measure.pi_eq fun A hA => ?_).symm
  have hN' : (N : ℝ≥0∞) ≠ 0 := by exact_mod_cast hN
  have key : ∀ n, ∀ B : Finset (Fin N), B.card = n →
      ν ((B : Set (Fin N)).pi A) = ∏ k ∈ B, μ (A k) := by
    intro n
    induction n with
    | zero =>
      intro B hB
      rw [Finset.card_eq_zero.1 hB, Finset.coe_empty, Set.empty_pi, Finset.prod_empty,
        measure_univ]
    | succ n ih =>
      intro B hB
      set a := ν ((B : Set (Fin N)).pi A)
      set P := ∏ k ∈ B, μ (A k)
      have hterm (i : Fin N) :
          resample μ i ν ((B : Set (Fin N)).pi A) = if i ∈ B then P else a := by
        rw [resample_apply_pi μ ν i B hA]
        split_ifs with hi
        · rw [ih (B.erase i) (by rw [Finset.card_erase_of_mem hi, hB]; rfl),
            Finset.prod_erase_mul _ _ hi]
        · rfl
      have h1 : (N : ℝ≥0∞)⁻¹ * ∑ i, (if i ∈ B then P else a) = a := by
        have h1 := congrArg (fun m : Measure (Fin N → S) => m ((B : Set (Fin N)).pi A)) h
        simpa only [FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul, hterm,
          ← Finset.mul_sum] using h1
      have hfix : ∑ i, (if i ∈ B then P else a) = ∑ _i : Fin N, a := by
        calc ∑ i, (if i ∈ B then P else a)
            = N * ((N : ℝ≥0∞)⁻¹ * ∑ i, (if i ∈ B then P else a)) := by
              rw [← mul_assoc, ENNReal.mul_inv_cancel hN' (ENNReal.natCast_ne_top N), one_mul]
          _ = ∑ _i : Fin N, a := by
              rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [← Finset.sum_add_sum_compl B, ← Finset.sum_add_sum_compl B (fun _ => a)] at hfix
      have hcompl : ∑ i ∈ Bᶜ, (if i ∈ B then P else a) = ∑ i ∈ Bᶜ, a :=
        Finset.sum_congr rfl fun i hi => ite_eq_right (Finset.mem_compl.1 hi)
      have hB' : ∑ i ∈ B, (if i ∈ B then P else a) = ∑ i ∈ B, P :=
        Finset.sum_congr rfl fun i hi => ite_eq_left hi
      rw [hcompl, hB', ENNReal.add_left_inj
        (ENNReal.sum_ne_top.2 fun _ _ => measure_ne_top ν _)] at hfix
      simp only [Finset.sum_const, nsmul_eq_mul] at hfix
      have hc : (B.card : ℝ≥0∞) ≠ 0 := by
        rw [hB]
        exact_mod_cast n.succ_ne_zero
      exact ((ENNReal.mul_right_inj hc (ENNReal.natCast_ne_top _)).1 hfix).symm
  simpa [Finset.coe_univ] using key _ Finset.univ rfl

end Resample

/-- **Update of a population of reactive strategies with mutation probability u.** `N` players
hold reactive strategies `x : Fin N → [0, 1]²`. In one update a focal player `i`, chosen uniformly
at random, mutates with probability `u`: its strategy is replaced by an independent draw from the
uniform law `volume` on `[0, 1]²`, and the other strategies are kept. With probability `1 - u` the
population takes an imitation step instead, with the kernel `κ` (in the pairwise comparison
process, the focal player imitates a random role model with a probability given by the Fermi
function of the payoff difference). The value is
`u • ∑ i, N⁻¹ • (ν ⊗ volume).map (fun (x, y) ↦ update x i y) + (1 - u) • ν.bind κ`, the sum
being empty when `N = 0`. When `ν` is a probability measure, the law of the strategies before the
update, and `κ` is a Markov kernel, giving the law after an imitation step from each state,
`populationUpdate u κ ν` is the law of the strategies after the update.

Source: Tkadlec, Hilbe and Nowak (2023), main text, "Model Framework" and Fig. 1C (mutation with
probability `u` to a random strategy, imitation otherwise, one randomly chosen player revising
per step in the Moran-type version), with new strategies drawn uniformly from the strategy space
(Materials and Methods, "Case u = 1 (No Selection)"); leaving the imitation kernel arbitrary is a
generalization made here. -/
@[expose] noncomputable def populationUpdate {N : ℕ} (u : I)
    (κ : Kernel (Fin N → I × I) (Fin N → I × I)) (ν : Measure (Fin N → I × I)) :
    Measure (Fin N → I × I) :=
  ENNReal.ofReal u • ∑ i : Fin N, (N : ℝ≥0∞)⁻¹ •
      (ν.prod volume).map (fun x => Function.update x.1 i x.2) +
    ENNReal.ofReal (σ u) • ν.bind κ

/-- **Average pairwise cooperation rate in a population of reactive strategies.** For the
strategies `x : Fin N → [0, 1]²` of `N` players and a real function `C` on pairs of strategies,
the average of `C (x i) (x j)` over the `N (N - 1)` ordered pairs `(i, j)` of distinct players.
It is `0` when `N ≤ 1`, as there is then no such pair and `x / 0 = 0`.

Source: Tkadlec, Hilbe and Nowak (2023), main text, "Model Framework" (the average cooperation
rate, "with the average being taken over all pairwise interactions"). -/
@[expose] noncomputable def populationCooperation {N : ℕ} (C : I × I → I × I → ℝ)
    (x : Fin N → I × I) : ℝ :=
  (∑ ij ∈ (Finset.univ : Finset (Fin N)).offDiag, C (x ij.1) (x ij.2)) /
    (Finset.univ : Finset (Fin N)).offDiag.card

-- With mutation probability `1`, every update resamples a uniformly chosen player.
private theorem populationUpdate_one {N : ℕ} (κ : Kernel (Fin N → I × I) (Fin N → I × I))
    (ν : Measure (Fin N → I × I)) :
    populationUpdate 1 κ ν = ∑ i : Fin N, (N : ℝ≥0∞)⁻¹ • resample volume i ν := by
  simp [populationUpdate, resample]

-- For `N ≠ 0`, a probability law is fixed by the update with mutation probability `1` exactly
-- when it is the product of uniform laws.
private theorem populationUpdate_one_eq_self_iff {N : ℕ} (hN : N ≠ 0)
    (κ : Kernel (Fin N → I × I) (Fin N → I × I)) (ν : Measure (Fin N → I × I))
    [IsProbabilityMeasure ν] :
    populationUpdate 1 κ ν = ν ↔ ν = Measure.pi fun _ => volume := by
  rw [populationUpdate_one]
  refine ⟨eq_pi_of_sum_resample volume hN ν, ?_⟩
  rintro rfl
  simp_rw [resample_pi]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ≥0∞,
    smul_smul, ENNReal.mul_inv_cancel (by exact_mod_cast hN) (ENNReal.natCast_ne_top N),
    one_smul]

-- For `N ≥ 2` and every version `C` of the long-run probability, the population average of `C`
-- has mean `1/2` under the product of uniform laws.
private theorem integral_populationCooperation {N : ℕ} (hN : 2 ≤ N) {C : I × I → I × I → ℝ}
    (hC : ∀ s₁ s₂ c, HasLongRunCooperation s₁ s₂ c → C s₁ s₂ = c) :
    ∫ x, populationCooperation C x ∂(Measure.pi fun _ : Fin N => (volume : Measure (I × I))) =
      1 / 2 := by
  have hpair : ∀ ij ∈ (Finset.univ : Finset (Fin N)).offDiag,
      Integrable (fun x : Fin N → I × I => C (x ij.1) (x ij.2)) (Measure.pi fun _ => volume) ∧
      ∫ x : Fin N → I × I, C (x ij.1) (x ij.2) ∂(Measure.pi fun _ => volume) = 1 / 2 := by
    rintro ⟨i, j⟩ hij
    have hne : i ≠ j := (Finset.mem_offDiag.1 hij).2.2
    have hind : iIndepFun (fun k (x : Fin N → I × I) => x k)
        (Measure.pi fun _ => (volume : Measure (I × I))) :=
      iIndepFun_pi (X := fun _ => id) fun _ => aemeasurable_id
    exact integrable_and_integral_comp_eq_half
      (measurePreserving_eval (fun _ => (volume : Measure (I × I))) i).hasLaw
      (measurePreserving_eval (fun _ => (volume : Measure (I × I))) j).hasLaw
      (hind.indepFun hne) hC
  unfold populationCooperation
  rw [integral_div, integral_finsetSum _ fun ij hij => (hpair ij hij).1,
    Finset.sum_congr rfl fun ij hij => (hpair ij hij).2, Finset.sum_const, nsmul_eq_mul]
  have hcard : ((Finset.univ : Finset (Fin N)).offDiag.card : ℝ) ≠ 0 := by
    have hmem : ((⟨0, by omega⟩ : Fin N), (⟨1, by omega⟩ : Fin N)) ∈
        (Finset.univ : Finset (Fin N)).offDiag := by
      simp [Finset.mem_offDiag]
    exact_mod_cast (Finset.card_pos.2 ⟨_, hmem⟩).ne'
  field_simp

/-- **Independent uniform reactive strategies cooperate with mean one half.** Let
`C : [0, 1]² → [0, 1]² → ℝ` satisfy `C s₁ s₂ = c` whenever `c` is the long-run probability that
the reactive strategy `s₁` cooperates against `s₂` (`HasLongRunCooperation s₁ s₂ c`), with
arbitrary values at the pairs that have none.

1. If `S₁` and `S₂` are independent random reactive strategies on a probability space, each
   uniformly distributed on the unit square (law `volume`), then `E[C(S₁, S₂)] = 1/2`.
2. Let `N ≥ 2` players update their strategies by `populationUpdate` with mutation probability
   `u = 1` and any imitation kernel `κ`. A probability law `ν` of their strategies is stationary,
   `populationUpdate 1 κ ν = ν`, exactly when the players hold independent strategies, each
   uniformly distributed on the unit square. Under that law, the expected average of `C` over the
   ordered pairs of distinct players (`populationCooperation C`) is `1/2`.

Source: Tkadlec, Hilbe and Nowak (2023), SI Appendix, Supplementary Note 2: item 1 is the identity
`∫∫ C(S, S') dS dS' = 1/2` proved for Lemma 2, with the involution `(p, q) ↦ (1 - q, 1 - p)`;
item 2 is Theorem 1 with Lemma 2, whose proof takes the strategies of a fixed pair of players to
be independent uniform draws when `u = 1` (main text, Materials and Methods, "Case u = 1").
Derived here: the statement for every choice of the values of `C` at the pairs without a long-run
probability, which form a null set, and the characterization of the stationary laws. -/
theorem random_reactive_cooperation_eq_half {C : I × I → I × I → ℝ}
    (hC : ∀ s₁ s₂ c, HasLongRunCooperation s₁ s₂ c → C s₁ s₂ = c) :
    (∀ (Ω : Type v) [MeasurableSpace Ω] (P : Measure Ω) (S₁ S₂ : Ω → I × I),
      HasLaw S₁ volume P → HasLaw S₂ volume P → IndepFun S₁ S₂ P →
        P[fun ω => C (S₁ ω) (S₂ ω)] = 1 / 2) ∧
    ∀ N : ℕ, 2 ≤ N → ∀ κ : Kernel (Fin N → I × I) (Fin N → I × I),
      (∀ ν : Measure (Fin N → I × I), IsProbabilityMeasure ν →
        (populationUpdate 1 κ ν = ν ↔ ν = Measure.pi fun _ => volume)) ∧
      ∫ x, populationCooperation C x ∂(Measure.pi fun _ : Fin N => (volume : Measure (I × I))) =
        1 / 2 :=
  ⟨fun _ _ _ _ _ h₁ h₂ h₁₂ => (integrable_and_integral_comp_eq_half h₁ h₂ h₁₂ hC).2,
    fun _ hN κ => ⟨fun ν _ => populationUpdate_one_eq_self_iff (by omega) κ ν,
      integral_populationCooperation hN hC⟩⟩

end Domains.Biology.Ecology.RandomReactiveCooperation
