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
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Probability.ProbabilityMassFunction.Basic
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
long-run probability. Consider a population of `N ≥ 2` players in which, at each update, a random
set of players revises, each of them mutating with probability `u` and imitating otherwise. When
`u = 1`, the law under which the players hold independent uniform strategies is stationary, and it
is the only stationary law when every player revises with positive probability; under it, the
expected average of the pairwise cooperation probabilities is `1/2`.

## Main definitions

* `HasLongRunCooperation s₁ s₂ c`: `c` is the long-run probability that the reactive strategy
  `s₁` cooperates against `s₂`.
* `populationUpdate ρ u κ ν`: the law of the players' strategies after one update, from the law
  `ν`, when the set of revising players has law `ρ`, each revising player mutates with probability
  `u`, and imitation follows the kernel `κ`.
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
the two-player identity. With `u = 1`, the update resamples the coordinates of a random set of
players. A law fixed by it agrees with the product law on every cylinder
`{x | ∀ k ∈ B, x k ∈ A k}`, by induction on the size of `B`, once every player is resampled with
positive probability. The source's Moran-type process takes the revising set to be one player
chosen uniformly at random, and its Wright–Fisher-type process takes it to be all players.

Supporting public results: `HasLongRunCooperation.unique` (a long-run probability is unique),
`hasLongRunCooperation_of_abs_mul_lt_one` (the closed form when `|ρ₁ ρ₂| < 1`, from
`ReactiveDonationGame.tendsto_reactive_cooperation_and_payoff_of_abs_mul_lt_one`),
`integral_comp_eq_half` (item 1 for independent uniform random strategies on any probability
space) and `isProbabilityMeasure_populationUpdate` (the update gives a probability law).

## References

* Josef Tkadlec, Christian Hilbe, and Martin A. Nowak, "Mutation enhances cooperation in direct
  reciprocity", Proc. Natl. Acad. Sci. USA 120 (2023), e2221080120: main text, "Model Framework"
  and Materials and Methods, "Case u = 1 (No Selection)"; SI Appendix, Supplementary Note 2,
  Lemma 1, Theorem 1 and Lemma 2. https://doi.org/10.1073/pnas.2221080120
-/

public section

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

-- For independent random strategies `S₁, S₂`, each with the uniform law on the unit square, and
-- every version `C` of the long-run probability, `E[C(S₁, S₂)] = 1/2`.
theorem integral_comp_eq_half {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {S₁ S₂ : Ω → I × I} (h₁ : HasLaw S₁ volume P) (h₂ : HasLaw S₂ volume P)
    (h₁₂ : IndepFun S₁ S₂ P) {C : I × I → I × I → ℝ}
    (hC : ∀ s₁ s₂ c, HasLongRunCooperation s₁ s₂ c → C s₁ s₂ = c) :
    P[fun ω => C (S₁ ω) (S₂ ω)] = 1 / 2 := by
  have := h₁.isProbabilityMeasure
  have hpair : HasLaw (fun ω => (S₁ ω, S₂ ω)) volume P := by
    refine ⟨h₁.aemeasurable.prodMk h₂.aemeasurable, ?_⟩
    rw [(indepFun_iff_map_prod_eq_prod_map_map h₁.aemeasurable h₂.aemeasurable).1 h₁₂,
      h₁.map_eq, h₂.map_eq]
    rfl
  obtain ⟨hint, hval⟩ := integrable_and_integral_eq_half hC
  rw [← hval]
  exact hpair.integral_comp hint.aestronglyMeasurable

end Expectation

section Resample

variable {S : Type*} [MeasurableSpace S] {N : ℕ}

-- The law of `x` with its coordinates in `R` replaced by those of `y`, for independent `x ∼ ν`
-- and `y ∼ μ^N` (any measures).
private noncomputable def resampleSet (μ : Measure S) (R : Finset (Fin N))
    (ν : Measure (Fin N → S)) : Measure (Fin N → S) :=
  (ν.prod (Measure.pi fun _ => μ)).map fun w i => if i ∈ R then w.2 i else w.1 i

-- The map that replaces the coordinates in `R` is measurable.
private theorem measurable_resampleSet_map (R : Finset (Fin N)) :
    Measurable fun w : (Fin N → S) × (Fin N → S) => fun i => if i ∈ R then w.2 i else w.1 i := by
  refine Measurable.of_eval fun i => ?_
  by_cases hi : i ∈ R
  · simp only [hi, ↓reduceIte]
    exact (measurable_pi_apply i).comp measurable_snd
  · simp only [hi, ↓reduceIte]
    exact (measurable_pi_apply i).comp measurable_fst

-- For an s-finite `ν` and a probability measure `μ`, the resampled law of a cylinder set.
private theorem resampleSet_apply_pi (μ : Measure S) [IsProbabilityMeasure μ]
    (ν : Measure (Fin N → S)) [SFinite ν] (R B : Finset (Fin N))
    {A : Fin N → Set S} (hA : ∀ k, MeasurableSet (A k)) :
    resampleSet μ R ν ((B : Set (Fin N)).pi A) =
      ν (((B \ R : Finset (Fin N)) : Set (Fin N)).pi A) * ∏ k ∈ B ∩ R, μ (A k) := by
  rw [resampleSet, Measure.map_apply (measurable_resampleSet_map R)
    (MeasurableSet.pi B.countable_toSet fun k _ => hA k)]
  have hpre : (fun w : (Fin N → S) × (Fin N → S) => fun i => if i ∈ R then w.2 i else w.1 i) ⁻¹'
      ((B : Set (Fin N)).pi A) =
        (((B \ R : Finset (Fin N)) : Set (Fin N)).pi A) ×ˢ
          (((B ∩ R : Finset (Fin N)) : Set (Fin N)).pi A) := by
    ext ⟨x, y⟩
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, Finset.mem_sdiff,
      Finset.mem_inter]
    constructor
    · intro h
      refine ⟨fun k hk => ?_, fun k hk => ?_⟩
      · simpa [hk.2] using h k hk.1
      · simpa [hk.2] using h k hk.1
    · rintro ⟨h₁, h₂⟩ k hk
      by_cases hkR : k ∈ R
      · simpa [hkR] using h₂ k ⟨hk, hkR⟩
      · simpa [hkR] using h₁ k ⟨hk, hkR⟩
  rw [hpre, Measure.prod_prod, Measure.pi_pi_finset]

-- For a probability measure `μ`, resampling the coordinates in `R` preserves `μ^N`.
private theorem resampleSet_pi (μ : Measure S) [IsProbabilityMeasure μ] (R : Finset (Fin N)) :
    resampleSet μ R (Measure.pi fun _ => μ) = Measure.pi fun _ => μ := by
  refine (Measure.pi_eq fun A hA => ?_).symm
  have h := resampleSet_apply_pi μ (Measure.pi fun _ => μ) R Finset.univ hA
  rw [Finset.coe_univ, Measure.pi_pi_finset, Finset.univ_inter] at h
  rw [h, Finset.prod_sdiff (Finset.subset_univ R)]

-- If a probability law `ν` on `S^N` is fixed by resampling, from a probability measure `μ`, the
-- coordinates of a random set with law `ρ` that contains each coordinate with positive
-- probability, then `ν = μ^N`.
private theorem eq_pi_of_sum_resampleSet (μ : Measure S) [IsProbabilityMeasure μ]
    (ρ : PMF (Finset (Fin N))) (hρ : ∀ i, ∃ R, i ∈ R ∧ ρ R ≠ 0)
    (ν : Measure (Fin N → S)) [IsProbabilityMeasure ν]
    (h : ∑ R, ρ R • resampleSet μ R ν = ν) : ν = Measure.pi fun _ => μ := by
  refine (Measure.pi_eq fun A hA => ?_).symm
  have hρ1 : ∑ R, ρ R = 1 := by
    rw [← ρ.tsum_coe, tsum_fintype]
  have key : ∀ n, ∀ B : Finset (Fin N), B.card ≤ n →
      ν ((B : Set (Fin N)).pi A) = ∏ k ∈ B, μ (A k) := by
    intro n
    induction n with
    | zero =>
      intro B hB
      rw [Finset.card_eq_zero.1 (Nat.le_zero.1 hB), Finset.coe_empty, Set.empty_pi,
        Finset.prod_empty, measure_univ]
    | succ n ih =>
      intro B hB
      obtain ⟨k, hk⟩ | hBe := B.eq_empty_or_nonempty.symm
      swap
      · exact ih B (by rw [hBe, Finset.card_empty]; exact Nat.zero_le n)
      set a := ν ((B : Set (Fin N)).pi A)
      set P := ∏ k ∈ B, μ (A k)
      have hterm (R : Finset (Fin N)) :
          resampleSet μ R ν ((B : Set (Fin N)).pi A) = if Disjoint B R then a else P := by
        rw [resampleSet_apply_pi μ ν R B hA]
        split_ifs with hBR
        · rw [Finset.sdiff_eq_self_of_disjoint hBR, Finset.disjoint_iff_inter_eq_empty.1 hBR,
            Finset.prod_empty, mul_one]
        · have hne := Finset.not_disjoint_iff_nonempty_inter.1 hBR
          have hcard := Finset.card_sdiff_add_card_inter B R
          have hpos := Finset.card_pos.2 hne
          rw [ih (B \ R) (by omega), ← Finset.sdiff_inter_self_left B R,
            Finset.prod_sdiff Finset.inter_subset_left]
      have h1 : ∑ R, ρ R * (if Disjoint B R then a else P) = a := by
        have h1 := congrArg (fun m : Measure (Fin N → S) => m ((B : Set (Fin N)).pi A)) h
        simpa only [FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul, hterm] using h1
      set d := ∑ R ∈ Finset.univ.filter (fun R => Disjoint B R), ρ R
      set b := ∑ R ∈ Finset.univ.filter (fun R => ¬Disjoint B R), ρ R
      have hsplit : ∑ R, ρ R * (if Disjoint B R then a else P) = d * a + b * P := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun R => Disjoint B R),
          Finset.sum_mul, Finset.sum_mul]
        congr 1 <;> refine Finset.sum_congr rfl fun R hR => ?_ <;>
          simp only [Finset.mem_filter] at hR <;> simp [hR.2]
      have hdb : d + b = 1 := by
        rw [Finset.sum_filter_add_sum_filter_not, hρ1]
      obtain ⟨R₀, hkR₀, hR₀⟩ := hρ k
      have hb0 : b ≠ 0 := by
        intro hb
        refine hR₀ (Finset.sum_eq_zero_iff.1 hb R₀ ?_)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact Finset.not_disjoint_iff.2 ⟨k, hk, hkR₀⟩
      have hbtop : b ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hdb ▸ le_add_self)
      have hdtop : d * a ≠ ⊤ :=
        ENNReal.mul_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top (hdb ▸ le_self_add))
          (measure_ne_top ν _)
      have heq : d * a + b * P = d * a + b * a := by
        rw [← hsplit, h1, ← add_mul, hdb, one_mul]
      rw [ENNReal.add_right_inj hdtop] at heq
      exact ((ENNReal.mul_right_inj hb0 hbtop).1 heq).symm
  simpa [Finset.coe_univ] using key _ Finset.univ le_rfl

end Resample

/-- **Update of a population of reactive strategies with mutation probability u.** `N` players
hold reactive strategies `x : Fin N → [0, 1]²`. In one update, a set `R` of revising players is
drawn from the law `ρ`. Independently, each player of `R` mutates with probability `u`, taking a
new strategy drawn from the uniform law `volume` on `[0, 1]²` independently of everything else,
and otherwise imitates, taking its entry `z i` of a vector `z` drawn from the kernel `κ` at the
current strategies `x`; the players outside `R` keep their strategies. The value is the sum, over
`R` and the set `M ⊆ R` of mutating players, of `ρ R * u ^ |M| * (1 - u) ^ |R \ M|` (with
`0 ^ 0 = 1`) times the push-forward of `(ν ⊗ₘ κ) ⊗ volume^N` under the map sending
`((x, z), y)` to the vector with entries `y i` for `i ∈ M`, `z i` for `i ∈ R \ M` and `x i`
otherwise. When `ν` is a probability measure, the law of the strategies before the update, and `κ`
is a Markov kernel, `populationUpdate ρ u κ ν` is the law of the strategies after the update.

Source: Tkadlec, Hilbe and Nowak (2023), main text, "Model Framework" and Fig. 1C: a revising
player mutates with probability `u` to a random strategy and otherwise imitates a random role
model with a probability given by the Fermi function of the payoff difference; one randomly
chosen player revises per step in the Moran-type version and all players in the Wright–Fisher-type
version, and new strategies are drawn uniformly from the strategy space (Materials and Methods,
"Case u = 1 (No Selection)"). The arbitrary law `ρ` and imitation kernel `κ` are a
generalization made here. -/
@[expose] noncomputable def populationUpdate {N : ℕ} (ρ : PMF (Finset (Fin N))) (u : I)
    (κ : Kernel (Fin N → I × I) (Fin N → I × I)) (ν : Measure (Fin N → I × I)) :
    Measure (Fin N → I × I) :=
  ∑ R, ∑ M ∈ R.powerset,
    (ρ R * ENNReal.ofReal u ^ M.card * ENNReal.ofReal (σ u) ^ (R \ M).card) •
      ((ν ⊗ₘ κ).prod (Measure.pi fun _ => volume)).map
        fun w i => if i ∈ M then w.2 i else if i ∈ R then w.1.2 i else w.1.1 i

/-- **Average of a pairwise function over ordered pairs of distinct players.** For the reactive
strategies `x : Fin N → [0, 1]²` of `N` players and a real function `C` on pairs of strategies,
the average of `C (x i) (x j)` over the `N (N - 1)` ordered pairs `(i, j)` of distinct players. It
is `0` when `N ≤ 1`, as there is then no such pair and `x / 0 = 0`.

Source: Tkadlec, Hilbe and Nowak (2023), main text, "Model Framework" (the average cooperation
rate, "with the average being taken over all pairwise interactions"). -/
@[expose] noncomputable def populationCooperation {N : ℕ} (C : I × I → I × I → ℝ)
    (x : Fin N → I × I) : ℝ :=
  (∑ ij ∈ (Finset.univ : Finset (Fin N)).offDiag, C (x ij.1) (x ij.2)) /
    (Finset.univ : Finset (Fin N)).offDiag.card

-- For a probability law `ν` and a Markov kernel `κ`, the update gives a probability law.
theorem isProbabilityMeasure_populationUpdate {N : ℕ} (ρ : PMF (Finset (Fin N))) (u : I)
    (κ : Kernel (Fin N → I × I) (Fin N → I × I)) [IsMarkovKernel κ]
    (ν : Measure (Fin N → I × I)) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (populationUpdate ρ u κ ν) := by
  have hρ1 : ∑ R, ρ R = 1 := by
    rw [← ρ.tsum_coe, tsum_fintype]
  have hu : ENNReal.ofReal u + ENNReal.ofReal (σ u) = 1 := by
    rw [← ENNReal.ofReal_add (unitInterval.nonneg u) (unitInterval.nonneg (σ u)), coe_symm_eq,
      add_sub_cancel, ENNReal.ofReal_one]
  constructor
  simp only [populationUpdate, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul]
  have hR (R : Finset (Fin N)) : ∑ M ∈ R.powerset,
      ρ R * ENNReal.ofReal u ^ M.card * ENNReal.ofReal (σ u) ^ (R \ M).card *
        (((ν ⊗ₘ κ).prod (Measure.pi fun _ => volume)).map
          fun w i => if i ∈ M then w.2 i else if i ∈ R then w.1.2 i else w.1.1 i) Set.univ =
      ρ R := by
    have hcongr : ∀ M ∈ R.powerset,
        ρ R * ENNReal.ofReal u ^ M.card * ENNReal.ofReal (σ u) ^ (R \ M).card *
          (((ν ⊗ₘ κ).prod (Measure.pi fun _ => volume)).map
            fun w i => if i ∈ M then w.2 i else if i ∈ R then w.1.2 i else w.1.1 i) Set.univ =
        ρ R * (ENNReal.ofReal u ^ M.card * ENNReal.ofReal (σ u) ^ (R.card - M.card)) := by
      intro M hM
      rw [measure_univ, mul_one, Finset.card_sdiff_of_subset (Finset.mem_powerset.1 hM),
        mul_assoc]
    rw [Finset.sum_congr rfl hcongr, ← Finset.mul_sum, Finset.sum_pow_mul_eq_add_pow, hu,
      one_pow, mul_one]
  rw [Finset.sum_congr rfl fun R _ => hR R, hρ1]

-- With mutation probability `1`, every revising player mutates: for a probability law `ν` and a
-- Markov kernel `κ`, the update resamples the coordinates of a random set with law `ρ`.
private theorem populationUpdate_one {N : ℕ} (ρ : PMF (Finset (Fin N)))
    (κ : Kernel (Fin N → I × I) (Fin N → I × I)) [IsMarkovKernel κ]
    (ν : Measure (Fin N → I × I)) [IsProbabilityMeasure ν] :
    populationUpdate ρ 1 κ ν = ∑ R, ρ R • resampleSet volume R ν := by
  unfold populationUpdate
  refine Finset.sum_congr rfl fun R _ => ?_
  rw [Finset.sum_eq_single R]
  · have hG : (fun w : ((Fin N → I × I) × (Fin N → I × I)) × (Fin N → I × I) =>
          fun i => if i ∈ R then w.2 i else if i ∈ R then w.1.2 i else w.1.1 i) =
        (fun w : (Fin N → I × I) × (Fin N → I × I) => fun i => if i ∈ R then w.2 i else w.1 i) ∘
          Prod.map Prod.fst id := by
      funext w i
      by_cases hi : i ∈ R <;> simp [hi]
    rw [hG, ← Measure.map_map (measurable_resampleSet_map R)
      (measurable_fst.prodMap measurable_id), ← Measure.map_prod_map _ _ measurable_fst
      measurable_id, Measure.map_id]
    have hfst : (ν ⊗ₘ κ).map Prod.fst = ν := Measure.fst_compProd ν κ
    rw [hfst]
    simp [resampleSet]
  · intro M hM hMR
    have hsub := Finset.mem_powerset.1 hM
    have hcard : (R \ M).card ≠ 0 := by
      intro h0
      exact hMR (Finset.Subset.antisymm hsub (Finset.sdiff_eq_empty_iff_subset.1
        (Finset.card_eq_zero.1 h0)))
    simp [zero_pow hcard]
  · intro hR
    exact absurd (Finset.mem_powerset_self R) hR

-- With mutation probability `1`, the product of uniform laws is stationary for every `ρ` and
-- Markov kernel `κ`.
private theorem populationUpdate_one_pi {N : ℕ} (ρ : PMF (Finset (Fin N)))
    (κ : Kernel (Fin N → I × I) (Fin N → I × I)) [IsMarkovKernel κ] :
    populationUpdate ρ 1 κ (Measure.pi fun _ => volume) = Measure.pi fun _ => volume := by
  rw [populationUpdate_one]
  simp_rw [resampleSet_pi]
  have hρ1 : ∑ R, ρ R = 1 := by
    rw [← ρ.tsum_coe, tsum_fintype]
  rw [← Finset.sum_smul, hρ1, one_smul]

-- For `N ≥ 2` and every version `C` of the long-run probability, the population average of `C`
-- has mean `1/2` under the product of uniform laws.
private theorem integral_populationCooperation {N : ℕ} (hN : 2 ≤ N) {C : I × I → I × I → ℝ}
    (hC : ∀ s₁ s₂ c, HasLongRunCooperation s₁ s₂ c → C s₁ s₂ = c) :
    ∫ x, populationCooperation C x ∂(Measure.pi fun _ : Fin N => (volume : Measure (I × I))) =
      1 / 2 := by
  have hpair : ∀ ij ∈ (Finset.univ : Finset (Fin N)).offDiag,
      ∫ x : Fin N → I × I, C (x ij.1) (x ij.2) ∂(Measure.pi fun _ => volume) = 1 / 2 := by
    rintro ⟨i, j⟩ hij
    have hne : i ≠ j := (Finset.mem_offDiag.1 hij).2.2
    have hind : iIndepFun (fun k (x : Fin N → I × I) => x k)
        (Measure.pi fun _ => (volume : Measure (I × I))) :=
      iIndepFun_pi (X := fun _ => id) fun _ => aemeasurable_id
    exact integral_comp_eq_half
      (measurePreserving_eval (fun _ => (volume : Measure (I × I))) i).hasLaw
      (measurePreserving_eval (fun _ => (volume : Measure (I × I))) j).hasLaw
      (hind.indepFun hne) hC
  unfold populationCooperation
  rw [integral_div, integral_finsetSum _ fun ij hij =>
      Integrable.of_integral_ne_zero (by rw [hpair ij hij]; norm_num),
    Finset.sum_congr rfl hpair, Finset.sum_const, nsmul_eq_mul]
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

1. For two strategies drawn independently and uniformly from the unit square, that is, under the
   product `volume` of the uniform laws on pairs `(s₁, s₂)`, `E[C(s₁, s₂)] = 1/2`.
2. Let `N ≥ 2` players update their strategies by `populationUpdate ρ u κ` with mutation
   probability `u = 1`, for any law `ρ` of the set of revising players and any Markov kernel `κ`
   of imitation. The law under which the players hold independent strategies, each uniform on
   the unit square, is stationary; when every player revises with positive probability under `ρ`,
   it is the only stationary probability law. Under it, the expected average of `C` over the
   ordered pairs of distinct players (`populationCooperation C`) is `1/2`.

Source: Tkadlec, Hilbe and Nowak (2023), SI Appendix, Supplementary Note 2: item 1 is the identity
`∫∫ C(S, S') dS dS' = 1/2` proved for Lemma 2, with the involution `(p, q) ↦ (1 - q, 1 - p)`;
item 2 is Theorem 1 with Lemma 2, whose proof takes the strategies of a fixed pair of players to
be independent uniform draws when `u = 1` (main text, Materials and Methods, "Case u = 1"). The
source's process takes `ρ` to pick one player uniformly at random (Moran-type version) or all
players (Wright–Fisher-type version). Derived here: the statement for every choice of the values
of `C` at the pairs without a long-run probability, which form a null set, and the
characterization of the stationary laws for a general `ρ`. -/
theorem random_reactive_cooperation_eq_half {C : I × I → I × I → ℝ}
    (hC : ∀ s₁ s₂ c, HasLongRunCooperation s₁ s₂ c → C s₁ s₂ = c) :
    ∫ x : (I × I) × (I × I), C x.1 x.2 = 1 / 2 ∧
    ∀ N : ℕ, 2 ≤ N → ∀ (ρ : PMF (Finset (Fin N)))
      (κ : Kernel (Fin N → I × I) (Fin N → I × I)) [IsMarkovKernel κ],
      populationUpdate ρ 1 κ (Measure.pi fun _ => volume) = (Measure.pi fun _ => volume) ∧
      ((∀ i, ∃ R, i ∈ R ∧ ρ R ≠ 0) → ∀ ν : Measure (Fin N → I × I), IsProbabilityMeasure ν →
        populationUpdate ρ 1 κ ν = ν → ν = Measure.pi fun _ => volume) ∧
      ∫ x, populationCooperation C x ∂(Measure.pi fun _ : Fin N => (volume : Measure (I × I))) =
        1 / 2 :=
  ⟨(integrable_and_integral_eq_half hC).2, fun _ hN ρ κ _ =>
    ⟨populationUpdate_one_pi ρ κ, fun hρ ν _ hν =>
      eq_pi_of_sum_resampleSet volume ρ hρ ν ((populationUpdate_one ρ κ ν).symm.trans hν),
      integral_populationCooperation hN hC⟩⟩

end Domains.Biology.Ecology.RandomReactiveCooperation
