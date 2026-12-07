/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.TeamGame.Positivity
public import Domains.Biology.Ecology.TeamGame.Regularity
public import Domains.Biology.Dynamics.CompetitiveAbility.Continuous
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Constrained adaptive dynamics of the function-valued team game

For at least two teams, the Nash equilibria of the continuous team game are the profiles of
positive constants, and those of the bounded measurable team game are the profiles of functions
equal almost everywhere on `[0, 1]` to positive constants. The adaptive dynamics `∂ₜ f = A f`, with
the mean-competitive-ability constraint imposed by projection, has the following properties on
`L^p[0, 1]` for `1 ≤ p ≤ ∞` (`constrainedAdaptiveDynamics`):

1. the only eigenvectors of `A` are the constants, with eigenvalue `0`;
2. the stationary points are the constants, and among admissible strategies they are the
   strategies played in Nash equilibria of the team game;
3. solutions exist; on the surface `MCA = 1/2` they keep `MCA = 1/2` and, for `p ≥ 2`, their `L²`
   norm; and they are as regular as the initial strategy;
4. an admissible strategy bounded below by a positive constant stays admissible, in its class,
   for a short time.

## Main definitions

* `IsEquilibriumStrategy P h1 ι f`: some team plays `f` in some Nash equilibrium of the team game
  of the teams `ι` with strategies in `P`.

## Main results

* `constrainedAdaptiveDynamics`: the Nash equilibria of the team game and the four items above.

## Implementation notes

* `adaptiveOperator_eq_zero_iff_continuous`, `adaptiveOperator_eq_zero_iff_bounded` (undocumented,
  as the page theorem collects them): for at least two teams, an admissible continuous, or bounded
  measurable, strategy is stationary exactly when it is an equilibrium strategy of the game of its
  class.
* The payoff is zero-sum and symmetric, `E[g, f] = -E[f, g]` (`payoff_swap`), and bilinear
  (`payoff_add_left`, `payoff_add_right`, `payoff_smul_left`, `payoff_smul_right`).
* The constant functions of `L^p[0, 1]` are Mathlib's `MeasureTheory.Lp.const`.
* Relation to main's continuous game of Menden-Deuer et al.
  (`Domains.Biology.Dynamics.CompetitiveAbility.Continuous`, undocumented results): its strategies
  are the admissible continuous strategies here (`isStrategy_iff_isContinuousStrategy`), its
  advantage is the payoff here (`adv_eq_payoff`), and its Nash equilibria and equilibrium
  strategies are those of the continuous team game (`isNash_teamGame_iff_isNash_game`,
  `isEquilibriumStrategy_extend_iff`), although its payoff is normalized by the total abundance.

## References

* C.-J. Karlsson, P. Gerlee and J. Rowlett, "An adaptive dynamics framework for microbial ecology
  and evolution", Sci. Rep. 15 (2025), 24307; numbering of arXiv:2401.17090v1 (the version read):
  Theorem 2.2, §3.1, Theorem 3.4, Proposition 3.6, Theorem 3.8 and Theorem 3.11.
* S. Menden-Deuer, J. Rowlett, M. Nursultanov, S. Collins and T. Rynearson, "Biodiversity of
  marine microbes is safeguarded by phenotypic heterogeneity in ecological traits", PLoS ONE
  16(8) (2021), e0254799, Theorem 1.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace Domains.Biology.Ecology.TeamGame

variable {p : ℝ≥0∞} [hp : Fact (1 ≤ p)]

/-! ### Equilibrium strategies -/

-- **Equilibrium strategy of the team game.** A strategy `f` is an equilibrium strategy of the
-- team game of the teams `ι`, with strategies in the class `P`, if some team plays `f` in some Nash
-- equilibrium.
def IsEquilibriumStrategy (P : (ℝ → ℝ) → Prop) (h1 : P fun _ => 1) (ι : Type*) [Fintype ι]
    [DecidableEq ι] (f : ℝ → ℝ) : Prop :=
  ∃ σ : ι → {g : ℝ → ℝ // P g}, (teamGame P h1 ι).IsNash σ ∧ ∃ i, (σ i : ℝ → ℝ) = f

-- An element of `L^p[0, 1]` is the constant `c` exactly when it is `c` almost everywhere.
omit hp in
private theorem eq_const_iff_ae {F : Lp ℝ p unitMeasure} {c : ℝ} :
    F = Lp.const p unitMeasure c ↔ (F : ℝ → ℝ) =ᵐ[unitMeasure] fun _ => c := by
  constructor
  · rintro rfl
    exact Lp.coeFn_const p unitMeasure c
  · intro h
    refine Lp.ext ?_
    filter_upwards [h, Lp.coeFn_const p unitMeasure c] with x h1 h2
    rw [h1, h2]
    rfl

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

-- A function with positive integral that is almost everywhere a constant `c` has `c > 0`.
private theorem const_pos_of_ae_eq {f : ℝ → ℝ} {c : ℝ} (hf : 0 < ∫ x in (0 : ℝ)..1, f x)
    (h : f =ᵐ[unitMeasure] fun _ => c) : 0 < c := by
  rw [intervalIntegral.integral_congr_ae_restrict (ae_restrict_of_ae_restrict_of_subset
    (uIoc_subset_uIcc.trans (uIcc_subset_Icc ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩)) h)] at hf
  simpa using hf

-- **Stationary continuous strategies are the equilibrium strategies.** For `1 ≤ p ≤ ∞` and at
-- least two teams, an admissible continuous strategy is a stationary point of the constrained
-- adaptive dynamics on `L^p[0, 1]` exactly when it is an equilibrium strategy of the continuous
-- team game.
theorem adaptiveOperator_eq_zero_iff_continuous [Nontrivial ι] {f : ℝ → ℝ}
    (hf : IsContinuousStrategy f) {F : Lp ℝ p unitMeasure} (hF : (F : ℝ → ℝ) =ᵐ[unitMeasure] f) :
    adaptiveOperator F = 0 ↔
      IsEquilibriumStrategy IsContinuousStrategy (isContinuousStrategy_const one_pos) ι f := by
  rw [adaptiveOperator_eq_zero_iff]
  constructor
  · rintro ⟨c, rfl⟩
    have hae : f =ᵐ[unitMeasure] fun _ => c := hF.symm.trans (Lp.coeFn_const p unitMeasure c)
    have hEq : EqOn f (fun _ => c) (Icc 0 1) :=
      Measure.eqOn_Icc_of_ae_eq volume zero_ne_one hae hf.1 continuousOn_const
    have hc := const_pos_of_ae_eq hf.2.2.1 hae
    obtain ⟨i⟩ := (inferInstance : Nonempty ι)
    exact ⟨fun _ => ⟨f, hf⟩, (isNash_continuous_iff _).2 fun _ => ⟨c, hc, hEq⟩, i, rfl⟩
  · rintro ⟨σ, hσ, i, rfl⟩
    obtain ⟨c, -, hc⟩ := (isNash_continuous_iff σ).1 hσ i
    refine ⟨c, eq_const_iff_ae.2 ?_⟩
    filter_upwards [hF, (ae_restrict_iff' measurableSet_Icc).2
      (Eventually.of_forall fun x hx => hx)] with x h1 hx
    rw [h1]
    exact hc x hx

-- **Stationary bounded measurable strategies are the equilibrium strategies.** For
-- `1 ≤ p ≤ ∞` and at least two teams, an admissible bounded measurable strategy is a stationary
-- point of the constrained adaptive dynamics on `L^p[0, 1]` exactly when it is an equilibrium
-- strategy of the bounded measurable team game.
theorem adaptiveOperator_eq_zero_iff_bounded [Nontrivial ι] {f : ℝ → ℝ}
    (hf : IsBoundedStrategy f) {F : Lp ℝ p unitMeasure} (hF : (F : ℝ → ℝ) =ᵐ[unitMeasure] f) :
    adaptiveOperator F = 0 ↔
      IsEquilibriumStrategy IsBoundedStrategy (isBoundedStrategy_const one_pos) ι f := by
  rw [adaptiveOperator_eq_zero_iff]
  constructor
  · rintro ⟨c, rfl⟩
    have hae : f =ᵐ[unitMeasure] fun _ => c := hF.symm.trans (Lp.coeFn_const p unitMeasure c)
    have hc := const_pos_of_ae_eq hf.2.2.2.1 hae
    obtain ⟨i⟩ := (inferInstance : Nonempty ι)
    exact ⟨fun _ => ⟨f, hf⟩, (isNash_bounded_iff _).2 fun _ => ⟨c, hc, hae⟩, i, rfl⟩
  · rintro ⟨σ, hσ, i, rfl⟩
    obtain ⟨c, -, hc⟩ := (isNash_bounded_iff σ).1 hσ i
    exact ⟨c, eq_const_iff_ae.2 (hF.trans hc)⟩

/-! ### The normalized game of Menden-Deuer et al. -/

section MendenDeuer

open Domains.Biology.Dynamics.CompetitiveAbility

-- Main's continuous strategies, continuous maps on the unit interval
-- (`Domains.Biology.Dynamics.CompetitiveAbility.Continuous.IsStrategy`), are this module's
-- admissible continuous strategies, through the extension `Continuous.extend`.
theorem isStrategy_iff_isContinuousStrategy (g : C(unitInterval, ℝ)) :
    Continuous.IsStrategy g ↔ IsContinuousStrategy (Continuous.extend g) := by
  have hc : ContinuousOn (Continuous.extend g) (Icc 0 1) :=
    (Continuous.continuous_extend g).continuousOn
  constructor
  · rintro ⟨h0, h1, h2⟩
    exact ⟨hc, fun x hx => by rw [Continuous.extend_of_mem g hx]; exact h0 _, h1, h2⟩
  · rintro ⟨-, h0, h1, h2⟩
    refine ⟨fun x => ?_, h1, h2⟩
    have := h0 x x.2
    rwa [Continuous.extend_of_mem g x.2] at this

-- The advantage `Continuous.adv` of main's continuous game is the payoff of the extensions; so
-- `payoff_swap` extends main's `Continuous.adv_swap` to integrable teams.
theorem adv_eq_payoff (f g : C(unitInterval, ℝ)) :
    Continuous.adv f g = payoff (Continuous.extend f) (Continuous.extend g) := rfl

-- An extension is the constant `c` on `[0, 1]` exactly when the map is the constant `c`.
private theorem extend_eq_const_iff (g : C(unitInterval, ℝ)) (c : ℝ) :
    (∀ x ∈ Icc (0 : ℝ) 1, Continuous.extend g x = c) ↔ ∀ x, g x = c := by
  constructor
  · intro h x
    have := h x x.2
    rwa [Continuous.extend_of_mem g x.2] at this
  · intro h x hx
    rw [Continuous.extend_of_mem g hx]
    exact h _

-- **The two games have the same Nash equilibria.** For `n ≥ 2` species with continuous
-- strategies, a profile is a Nash equilibrium of Karlsson et al.'s team game, with the
-- unnormalized payoff against the sum of the other teams, exactly when it is one of main's
-- continuous game of Menden-Deuer et al. (`Continuous.game`), with the payoff normalized by the
-- total abundance.
theorem isNash_teamGame_iff_isNash_game {n : ℕ} (hn : 2 ≤ n)
    (σ : Fin n → Continuous.strategies) :
    (teamGame IsContinuousStrategy (isContinuousStrategy_const one_pos) (Fin n)).IsNash
        (fun k => ⟨Continuous.extend (σ k), (isStrategy_iff_isContinuousStrategy _).1 (σ k).2⟩) ↔
      (Continuous.game n).IsNash σ := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
  rw [isNash_continuous_iff, Continuous.isNash_iff_constants hn]
  refine forall_congr' fun k => ?_
  constructor
  · rintro ⟨c, -, hc⟩
    have hg := (extend_eq_const_iff (σ k) c).1 hc
    exact fun x y => (hg x).trans (hg y).symm
  · intro hk
    obtain ⟨c, hc, hgc⟩ := (Continuous.isStrategy_and_mem_constants_iff _).1 ⟨(σ k).2, hk⟩
    exact ⟨c, hc, (extend_eq_const_iff (σ k) c).2 hgc⟩

-- Equilibrium strategies: for `n ≥ 2`, the extension of a continuous map is an equilibrium
-- strategy of the continuous team game exactly when the map is one of main's continuous game
-- (`Continuous.IsEquilibriumStrategy`).
theorem isEquilibriumStrategy_extend_iff {n : ℕ} (hn : 2 ≤ n) (g : C(unitInterval, ℝ)) :
    IsEquilibriumStrategy IsContinuousStrategy (isContinuousStrategy_const one_pos) (Fin n)
        (Continuous.extend g) ↔ Continuous.IsEquilibriumStrategy n g := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
  rw [Continuous.isEquilibriumStrategy_iff_constants hn,
    Continuous.isStrategy_and_mem_constants_iff]
  constructor
  · rintro ⟨σ, hσ, i, hi⟩
    obtain ⟨c, hc, hfc⟩ := (isNash_continuous_iff σ).1 hσ i
    rw [hi] at hfc
    exact ⟨c, hc, (extend_eq_const_iff g c).1 hfc⟩
  · rintro ⟨c, hc, hgc⟩
    have hs : IsContinuousStrategy (Continuous.extend g) :=
      (isStrategy_iff_isContinuousStrategy g).1
        ((Continuous.isStrategy_and_mem_constants_iff g).2 ⟨c, hc, hgc⟩).1
    exact ⟨fun _ => ⟨Continuous.extend g, hs⟩, (isNash_continuous_iff _).2 fun _ =>
      ⟨c, hc, (extend_eq_const_iff g c).2 hgc⟩, ⟨0, by omega⟩, rfl⟩

end MendenDeuer

/-! ### The page theorem -/

/-- **Constrained adaptive dynamics of the function-valued team game.** Fix `1 ≤ p ≤ ∞` and a
finite set `ι` of at least two teams, and let `A` be the constrained operator on `L^p[0, 1]`,
with `H(0) = 1`.

0. (Nash equilibria) In the continuous game of the teams `ι`, a profile is a Nash equilibrium
   exactly when every team plays a positive constant function on `[0, 1]`; in the bounded
   measurable game, exactly when every team plays a function equal almost everywhere on `[0, 1]` to
   a positive constant. The constants need not be equal.
1. (Spectrum) If `A f = λ f` with `f ≠ 0`, then `λ = 0` and `f` is constant.
2. (Stationary points are Nash equilibria) `A f = 0` exactly when `f` is constant; an admissible
   continuous, or bounded measurable, strategy is stationary exactly when it is an equilibrium
   strategy of the team game of its class.
3. (Well-posedness) For every `f₀ ∈ L^p[0, 1]`, the problem `∂ₜ f = A f`, `f(0) = f₀` has a
   solution `α` on `[0, ∞)`, continuous there, with `α 0 = f₀` and the right derivative `A (α t)`
   at every `t ≥ 0`, such that: if `∫₀¹ f₀ ≠ 0` and `MCA(f₀) = 1/2`, then
   `MCA(α t) = 1/2` for all `t ≥ 0`, and if moreover `p ≥ 2`, then `‖α t‖_{L²} = ‖f₀‖_{L²}`; if
   `f₀` is `C^k` on `[0, 1]`, so is `α t` for every `t ≥ 0`; and
4. (Positivity for short times) if `f₀` is the class of an admissible continuous, or bounded
   measurable, strategy `f` with `f ≥ K > 0` on `[0, 1]`, then for some `T > 0`, `α t` is the
   class of an admissible strategy of the same class for every `t ∈ [0, T]`.

Source's version: Theorem 2.2 states the forward direction of item 0 without proof, citing
Menden-Deuer et al., Theorem 1, which characterizes the equilibria for continuous strategies with
the payoff normalized by the total abundance and including the competition within each species;
both directions are proved here, and Theorem 2.2 does not state the converse. For continuous
strategies, the equilibria of the two games coincide (`isNash_teamGame_iff_isNash_game`).

Source's version: the source identifies the strategies of the bounded measurable game with
elements of `L^∞[0, 1]`, so functions equal almost everywhere are the same strategy there, and it
states the positivity of item 4 for the solution in `L^∞[0, 1]` (Theorem 3.11). The source writes
the equation of item 3 with `d/dt` and builds a piecewise `C¹` solution, with a one-sided
derivative at the switching time (Lemma 3.7, Theorem 3.8).

Source: C.-J. Karlsson, P. Gerlee and J. Rowlett, "An adaptive dynamics framework for microbial
ecology and evolution", Sci. Rep. 15 (2025), 24307; numbering of arXiv:2401.17090v1 (the version
read), Theorem 2.2 (the forward direction of item 0, which cites S. Menden-Deuer, J. Rowlett,
M. Nursultanov, S. Collins and T. Rynearson, PLoS ONE 16(8) (2021), e0254799, Theorem 1),
Theorem 3.4, Proposition 3.6, Theorem 3.8 and Theorem 3.11. -/
theorem constrainedAdaptiveDynamics (ι : Type*) [Fintype ι] [DecidableEq ι] [Nontrivial ι] :
    (∀ σ : ι → {f : ℝ → ℝ // IsContinuousStrategy f},
      (teamGame IsContinuousStrategy (isContinuousStrategy_const one_pos) ι).IsNash σ ↔
        ∀ i, ∃ c > 0, ∀ x ∈ Icc (0 : ℝ) 1, (σ i : ℝ → ℝ) x = c) ∧
    (∀ σ : ι → {f : ℝ → ℝ // IsBoundedStrategy f},
      (teamGame IsBoundedStrategy (isBoundedStrategy_const one_pos) ι).IsNash σ ↔
        ∀ i, ∃ c > 0, ∀ᵐ x ∂(volume.restrict (Icc (0 : ℝ) 1)), (σ i : ℝ → ℝ) x = c) ∧
    (∀ (f : Lp ℝ p unitMeasure) (l : ℝ), f ≠ 0 → adaptiveOperator f = l • f →
      l = 0 ∧ ∃ c, f = Lp.const p unitMeasure c) ∧
    (∀ f : Lp ℝ p unitMeasure, adaptiveOperator f = 0 ↔ ∃ c, f = Lp.const p unitMeasure c) ∧
    (∀ (f : ℝ → ℝ) (F : Lp ℝ p unitMeasure), IsContinuousStrategy f →
      (F : ℝ → ℝ) =ᵐ[unitMeasure] f → (adaptiveOperator F = 0 ↔
        IsEquilibriumStrategy IsContinuousStrategy (isContinuousStrategy_const one_pos) ι f)) ∧
    (∀ (f : ℝ → ℝ) (F : Lp ℝ p unitMeasure), IsBoundedStrategy f →
      (F : ℝ → ℝ) =ᵐ[unitMeasure] f → (adaptiveOperator F = 0 ↔
        IsEquilibriumStrategy IsBoundedStrategy (isBoundedStrategy_const one_pos) ι f)) ∧
    ∀ f₀ : Lp ℝ p unitMeasure, ∃ α : ℝ → Lp ℝ p unitMeasure, IsAdaptiveSolution f₀ α ∧
      ((∫ x in (0 : ℝ)..1, f₀ x) ≠ 0 → meanAbility f₀ = 1 / 2 → ∀ t, 0 ≤ t →
        meanAbility (α t) = 1 / 2 ∧
          (2 ≤ p → eLpNorm (α t) 2 unitMeasure = eLpNorm f₀ 2 unitMeasure)) ∧
      (∀ k : ℕ, HasContDiffRep k f₀ → ∀ t, 0 ≤ t → HasContDiffRep k (α t)) ∧
      ∀ (f : ℝ → ℝ) (K : ℝ), 0 < K → (∀ x ∈ Icc (0 : ℝ) 1, K ≤ f x) →
        (f₀ : ℝ → ℝ) =ᵐ[unitMeasure] f →
        (IsContinuousStrategy f → ∃ T > 0, ∀ t ∈ Icc 0 T, ∃ h : ℝ → ℝ,
          IsContinuousStrategy h ∧ (α t : ℝ → ℝ) =ᵐ[unitMeasure] h) ∧
        (IsBoundedStrategy f → ∃ T > 0, ∀ t ∈ Icc 0 T, ∃ h : ℝ → ℝ,
          IsBoundedStrategy h ∧ (α t : ℝ → ℝ) =ᵐ[unitMeasure] h) := by
  refine ⟨isNash_continuous_iff, isNash_bounded_iff,
    fun f l hf h => eq_const_of_adaptiveOperator_eq hf h, adaptiveOperator_eq_zero_iff,
    fun f F hf hF => adaptiveOperator_eq_zero_iff_continuous hf hF,
    fun f F hf hF => adaptiveOperator_eq_zero_iff_bounded hf hF, fun f₀ => ?_⟩
  refine ⟨adaptiveSolution f₀, isAdaptiveSolution f₀, fun h0 hmca t _ => ?_,
    fun k hk t _ => hasContDiffRep_adaptiveSolution hk t, fun f K hK hfK hf =>
      ⟨fun hc => exists_isContinuousStrategy_adaptiveSolution hc hf hK hfK,
        fun hb => exists_isBoundedStrategy_adaptiveSolution hb hf hK hfK⟩⟩
  have h0' : massFunctional f₀ ≠ 0 := by rwa [massFunctional_apply]
  refine ⟨meanAbility_adaptiveSolution h0' hmca t, fun hp2 => ?_⟩
  exact eLpNorm_two_adaptiveSolution hp2 ((meanAbility_eq_half_iff f₀ h0').1 hmca) t

end Domains.Biology.Ecology.TeamGame
