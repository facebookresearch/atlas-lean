/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.StrategicGame
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Module.Submodule.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Linarith

/-!
# Population contests: Nash equilibria of mass-normalized alternating payoffs

Each of `n` players chooses a population `x` from a set `S` of admissible populations in a
real vector space `V`. A linear map `mass` gives each population its size, and an alternating
bilinear form `adv` (so `adv x x = 0`) gives the net advantage of one population over another
in pairwise encounters. Player `k`'s payoff at the profile `σ` is the advantage of its own
population over the pooled population of all players, normalized by the pooled mass:

`payoff σ k = adv (σ k) (∑ ℓ, σ ℓ) / mass (∑ ℓ, σ ℓ)`.

Since `adv` is alternating, competition within a population cancels, so the payoff only
depends on how `σ k` fares against the pooled population `others σ k` of the other players.
This is the payoff of the competition games of Menden-Deuer, Rowlett, Nursultanov, Collins and
Rynearson between species with distributions of competitive abilities.

## Main definitions

* `PopulationContest.game S mass adv n`: the `n`-player strategic game with these payoffs.
* `PopulationContest.IsUnbeatable S adv O`: no admissible population has a positive
  advantage over `O`.
* `PopulationContest.IsEquilibriumStrategy S mass adv n x`: `x` is the strategy of some player
  in some Nash equilibrium of the `n`-player game.

## Main results

All results assume that `S` is closed under addition, that `mass` is positive on `S` and that
`adv` is alternating.

* `PopulationContest.isNash_iff`: with at least two players, a profile is a Nash equilibrium
  if and only if, for every player, the pooled population of the other players is unbeatable
  and the player's own population breaks even against it.
* `PopulationContest.isNash_iff_forall_mem`: if the unbeatable admissible populations are
  exactly the admissible populations in a submodule `W`, then, with at least two players, a
  profile is a Nash equilibrium if and only if every player's population lies in `W`.
* `PopulationContest.isEquilibriumStrategy_iff`: under the same assumption, with at least two
  players, the equilibrium strategies are exactly the admissible populations in `W`.
* `PopulationContest.IsEquilibriumStrategy.sum`: under the same assumption, with at least two
  players, a sum of finitely many (at least one) equilibrium strategies is an equilibrium
  strategy.

## References

* S. Menden-Deuer, J. Rowlett, M. Nursultanov, S. Collins and T. Rynearson, "Biodiversity of
  marine microbes is safeguarded by phenotypic heterogeneity in ecological traits", PLoS ONE
  16(8) (2021) e0254799, Definitions 1-3, Eqs (3)-(4), and the proofs of Theorem 1 in the S1
  and S2 Appendices, <https://doi.org/10.1371/journal.pone.0254799>.
-/

@[expose] public section

namespace MathlibExt.GameTheory

namespace PopulationContest

open Finset

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- **Pooled population of the other players of a population contest.** The pooled population
`∑ ℓ ≠ k, σ ℓ` of the players other than `k` at the profile `σ`.

Source: Menden-Deuer, Rowlett, Nursultanov, Collins and Rynearson, PLoS ONE 16(8) (2021)
e0254799, S1 and S2 Appendices, proofs of Theorem 1 (the pooled strategies
`B_k = ∑ ℓ ≠ k, A_ℓ` and `g_k = ∑ ℓ ≠ k, f_ℓ`). -/
def others {n : ℕ} (σ : Fin n → V) (k : Fin n) : V :=
  ∑ ℓ ∈ univ.erase k, σ ℓ

/-- **Population contest payoff.** Player `k`'s payoff at the profile `σ` is the advantage
`adv (σ k) (∑ ℓ, σ ℓ)` of its population over the pooled population of all players, divided by
the pooled mass `mass (∑ ℓ, σ ℓ)` (with `x / 0 = 0`).

Source: Menden-Deuer, Rowlett, Nursultanov, Collins and Rynearson, PLoS ONE 16(8) (2021)
e0254799, Eqs (3)-(4), for their advantage and abundance functionals; stated here for any
linear `mass` and bilinear `adv`. -/
noncomputable def payoff (mass : V →ₗ[ℝ] ℝ) (adv : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) {n : ℕ}
    (σ : Fin n → V) (k : Fin n) : ℝ :=
  adv (σ k) (∑ ℓ, σ ℓ) / mass (∑ ℓ, σ ℓ)

/-- **Population contest game.** The `n`-player strategic game in which every player chooses a
population from the nonempty set `S` and player `k`'s payoff at the profile `σ` is
`adv (σ k) (∑ ℓ, σ ℓ) / mass (∑ ℓ, σ ℓ)` (with `x / 0 = 0`).

Source: Menden-Deuer, Rowlett, Nursultanov, Collins and Rynearson, PLoS ONE 16(8) (2021)
e0254799, Definitions 1-3 and Eqs (3)-(4), for their advantage and abundance functionals;
stated here for any set `S`, linear `mass` and bilinear `adv`. -/
noncomputable def game (S : Set V) [Nonempty S] (mass : V →ₗ[ℝ] ℝ)
    (adv : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (n : ℕ) : StrategicGame (Fin n) fun _ ↦ S where
  payoff k σ := payoff mass adv (fun ℓ ↦ (σ ℓ : V)) k
  strategy_nonempty _ := inferInstance

/-- **Unbeatable population.** The population `O` is unbeatable among the admissible
populations `S` when no `x ∈ S` has a positive advantage `adv x O` over it.

Source: Menden-Deuer, Rowlett, Nursultanov, Collins and Rynearson, PLoS ONE 16(8) (2021)
e0254799, S1 and S2 Appendices (the property of the pooled competitors in the proofs of
Theorem 1); stated here for any `S` and `adv`. -/
def IsUnbeatable (S : Set V) (adv : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (O : V) : Prop :=
  ∀ x ∈ S, adv x O ≤ 0

/-- **Equilibrium strategy of a population contest.** The population `x` is an equilibrium
strategy of the `n`-player game when it is the strategy of some player in some Nash
equilibrium.

Source: Menden-Deuer, Rowlett, Nursultanov, Collins and Rynearson, PLoS ONE 16(8) (2021)
e0254799, Definition 3 ("the strategies that comprise an equilibrium point are equilibrium
strategies"). -/
def IsEquilibriumStrategy (S : Set V) [Nonempty S] (mass : V →ₗ[ℝ] ℝ)
    (adv : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (n : ℕ) (x : V) : Prop :=
  ∃ σ : Fin n → S, (game S mass adv n).IsNash σ ∧ ∃ k, (σ k : V) = x

section Basic

variable {adv : V →ₗ[ℝ] V →ₗ[ℝ] ℝ}

-- An alternating bilinear form is antisymmetric.
lemma adv_swap (hadv : ∀ x, adv x x = 0) (x y : V) : adv x y = -adv y x := by
  have h := hadv (x + y)
  simp only [map_add, LinearMap.add_apply, hadv x, hadv y, zero_add, add_zero] at h
  linarith

omit [Module ℝ V] in
-- The pooled population of all players is player `k`'s plus that of the others.
lemma sum_eq_add_others {n : ℕ} (σ : Fin n → V) (k : Fin n) :
    ∑ ℓ, σ ℓ = σ k + others σ k :=
  (add_sum_erase _ _ (mem_univ k)).symm

omit [Module ℝ V] in
-- Replacing player `k`'s population does not change the others' pooled population.
lemma others_update {n : ℕ} (σ : Fin n → V) (k : Fin n) (x : V) :
    others (Function.update σ k x) k = others σ k :=
  sum_congr rfl fun _ hℓ ↦ Function.update_of_ne (ne_of_mem_erase hℓ) _ _

-- For an alternating `adv`, competition within a population cancels from the payoff.
lemma payoff_eq (mass : V →ₗ[ℝ] ℝ) (hadv : ∀ x, adv x x = 0) {n : ℕ} (σ : Fin n → V)
    (k : Fin n) : payoff mass adv σ k = adv (σ k) (others σ k) / mass (∑ ℓ, σ ℓ) := by
  rw [payoff, sum_eq_add_others σ k, map_add, hadv, zero_add]

-- For an alternating `adv`, the payoffs of all players sum to zero.
lemma sum_payoff (mass : V →ₗ[ℝ] ℝ) (hadv : ∀ x, adv x x = 0) {n : ℕ} (σ : Fin n → V) :
    ∑ k, payoff mass adv σ k = 0 := by
  simp only [payoff, ← sum_div, ← LinearMap.sum_apply, ← map_sum, hadv, zero_div]

omit [Module ℝ V] in
-- With at least two players, the others' pooled population is admissible.
lemma others_mem {S : Set V} (hS : ∀ x ∈ S, ∀ y ∈ S, x + y ∈ S) {n : ℕ} (hn : 2 ≤ n)
    (σ : Fin n → V) (hσ : ∀ ℓ, σ ℓ ∈ S) (k : Fin n) : others σ k ∈ S := by
  refine sum_induction_nonempty _ (· ∈ S) (fun x y hx hy ↦ hS x hx y hy) ?_
    (fun ℓ _ ↦ hσ ℓ)
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : Fin n, ℓ ≠ k := by
    by_cases hk : (k : ℕ) = 0
    · exact ⟨⟨1, by omega⟩, fun h ↦ by simp [Fin.ext_iff] at h; omega⟩
    · exact ⟨⟨0, by omega⟩, fun h ↦ hk (by simp [Fin.ext_iff] at h; omega)⟩
  exact ⟨ℓ, mem_erase.mpr ⟨hℓ, mem_univ _⟩⟩

end Basic

variable {S : Set V} [Nonempty S] {mass : V →ₗ[ℝ] ℝ} {adv : V →ₗ[ℝ] V →ₗ[ℝ] ℝ}

/-- **Nash equilibria of a population contest.** Let `S` be closed under addition, `mass`
positive on `S` and `adv` alternating. With at least two players, a profile `σ` is a Nash
equilibrium of `game S mass adv n` if and only if, for every player `k`, the pooled population
`others σ k` of the other players is unbeatable among `S` and `σ k` breaks even against it,
`adv (σ k) (others σ k) = 0`.

Source: Menden-Deuer, Rowlett, Nursultanov, Collins and Rynearson, PLoS ONE 16(8) (2021)
e0254799, S1 and S2 Appendices, proofs of Theorem 1 (for their two models); stated and
derived here for any such `S`, `mass` and `adv`. -/
theorem isNash_iff (hS : ∀ x ∈ S, ∀ y ∈ S, x + y ∈ S) (hmass : ∀ x ∈ S, 0 < mass x)
    (hadv : ∀ x, adv x x = 0) {n : ℕ} (hn : 2 ≤ n) (σ : Fin n → S) :
    (game S mass adv n).IsNash σ ↔
      ∀ k, adv (σ k) (others (fun ℓ ↦ (σ ℓ : V)) k) = 0 ∧
        IsUnbeatable S adv (others (fun ℓ ↦ (σ ℓ : V)) k) := by
  set τ : Fin n → V := fun ℓ ↦ (σ ℓ : V) with hτ
  have hτS : ∀ ℓ, τ ℓ ∈ S := fun ℓ ↦ (σ ℓ).2
  have hOS : ∀ k, others τ k ∈ S := others_mem hS hn τ hτS
  have hTpos : 0 < mass (∑ ℓ, τ ℓ) := by
    obtain ⟨k⟩ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    rw [sum_eq_add_others τ k]
    exact hmass _ (hS _ (hτS k) _ (hOS k))
  -- the payoff of player `k` after deviating to `x`
  have hdev : ∀ k (x : S), (game S mass adv n).payoff k (Function.update σ k x) =
      adv x (others τ k) / mass (x + others τ k) := by
    intro k x
    have hcoe : (fun ℓ ↦ ((Function.update σ k x ℓ : S) : V)) =
        Function.update τ k (x : V) := by
      funext ℓ
      by_cases hℓ : ℓ = k
      · subst hℓ; simp
      · simp [Function.update_of_ne hℓ, hτ]
    change payoff mass adv (fun ℓ ↦ ((Function.update σ k x ℓ : S) : V)) k = _
    rw [hcoe, payoff_eq mass hadv, sum_eq_add_others _ k, others_update]
    simp
  have hpay : ∀ k, (game S mass adv n).payoff k σ =
      adv (τ k) (others τ k) / mass (∑ ℓ, τ ℓ) := fun k ↦ payoff_eq mass hadv τ k
  rw [StrategicGame.isNash_iff_update_le]
  constructor
  · intro h
    -- every equilibrium payoff is nonnegative: deviating to the others' pool gives `0`
    have hnn : ∀ k, 0 ≤ (game S mass adv n).payoff k σ := by
      intro k
      have := h k ⟨others τ k, hOS k⟩
      rwa [hdev, hadv, zero_div] at this
    -- and the payoffs sum to zero
    have hsum : ∑ k, (game S mass adv n).payoff k σ = 0 := sum_payoff mass hadv τ
    have hzero : ∀ k, (game S mass adv n).payoff k σ = 0 := fun k ↦
      (sum_eq_zero_iff_of_nonneg fun k _ ↦ hnn k).mp hsum k (mem_univ k)
    intro k
    refine ⟨?_, fun x hx ↦ ?_⟩
    · have := hzero k
      rw [hpay, div_eq_zero_iff] at this
      exact this.resolve_right hTpos.ne'
    · have := h k ⟨x, hx⟩
      rw [hdev, hzero k] at this
      exact (div_nonpos_iff.mp this).elim (fun h' ↦ absurd h'.2
        (not_le.mpr (hmass _ (hS _ hx _ (hOS k))))) (fun h' ↦ h'.1)
  · intro h k x
    rw [hdev, hpay, (h k).1, zero_div]
    exact div_nonpos_of_nonpos_of_nonneg ((h k).2 x x.2) (hmass _ (hS _ x.2 _ (hOS k))).le

/-- **Nash equilibria of a population contest with a linear unbeatable class.** Let `S` be
closed under addition, `mass` positive on `S` and `adv` alternating, and let `W` be a
submodule such that an admissible population is unbeatable among `S` exactly when it lies in
`W`. With at least two players, a profile is a Nash equilibrium of `game S mass adv n` if and
only if every player's population lies in `W`.

Source: Menden-Deuer, Rowlett, Nursultanov, Collins and Rynearson, PLoS ONE 16(8) (2021)
e0254799, S1 and S2 Appendices, proofs of Theorem 1 (for their two models); stated and
derived here for any such `S`, `mass`, `adv` and `W`. -/
theorem isNash_iff_forall_mem (hS : ∀ x ∈ S, ∀ y ∈ S, x + y ∈ S)
    (hmass : ∀ x ∈ S, 0 < mass x) (hadv : ∀ x, adv x x = 0) (W : Submodule ℝ V)
    (hW : ∀ O ∈ S, IsUnbeatable S adv O ↔ O ∈ W) {n : ℕ} (hn : 2 ≤ n) (σ : Fin n → S) :
    (game S mass adv n).IsNash σ ↔ ∀ k, (σ k : V) ∈ W := by
  set τ : Fin n → V := fun ℓ ↦ (σ ℓ : V) with hτ
  have hτS : ∀ ℓ, τ ℓ ∈ S := fun ℓ ↦ (σ ℓ).2
  have hOS : ∀ k, others τ k ∈ S := others_mem hS hn τ hτS
  rw [isNash_iff hS hmass hadv hn σ]
  constructor
  · intro h
    have hOW : ∀ k, others τ k ∈ W := fun k ↦ (hW _ (hOS k)).mp (h k).2
    -- the pooled population of all players lies in `W`
    have hsum : ∑ k, others τ k = ((n : ℝ) - 1) • ∑ ℓ, τ ℓ := by
      have : ∀ k, others τ k = ∑ ℓ, τ ℓ - τ k := fun k ↦ by
        rw [sum_eq_add_others τ k]; abel
      simp only [this, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, sub_smul,
        one_smul, ← Nat.cast_smul_eq_nsmul ℝ]
    have hT : ∑ ℓ, τ ℓ ∈ W := by
      have h1 : ((n : ℝ) - 1) • ∑ ℓ, τ ℓ ∈ W := hsum ▸ W.sum_mem fun k _ ↦ hOW k
      have hn' : ((n : ℝ) - 1) ≠ 0 := by
        have : (2 : ℝ) ≤ n := by exact_mod_cast hn
        linarith
      simpa [smul_smul, inv_mul_cancel₀ hn'] using W.smul_mem ((n : ℝ) - 1)⁻¹ h1
    intro k
    have : τ k = ∑ ℓ, τ ℓ - others τ k := by rw [sum_eq_add_others τ k]; abel
    rw [show (σ k : V) = τ k from rfl, this]
    exact W.sub_mem hT (hOW k)
  · intro h k
    have hOW : others τ k ∈ W := W.sum_mem fun ℓ _ ↦ h ℓ
    have hunb : IsUnbeatable S adv (others τ k) := (hW _ (hOS k)).mpr hOW
    refine ⟨le_antisymm (hunb _ (σ k).2) ?_, hunb⟩
    have := (hW _ (σ k).2).mpr (h k) _ (hOS k)
    rw [adv_swap hadv]
    linarith

/-- **Equilibrium strategies of a population contest.** Let `S` be closed under addition,
`mass` positive on `S` and `adv` alternating, and let `W` be a submodule such that an
admissible population is unbeatable among `S` exactly when it lies in `W`. With at least two
players, a population is an equilibrium strategy of `game S mass adv n` if and only if it is
admissible and lies in `W`.

Source: Menden-Deuer, Rowlett, Nursultanov, Collins and Rynearson, PLoS ONE 16(8) (2021)
e0254799, S1 and S2 Appendices, proofs of Theorem 1 (for their two models); stated and
derived here for any such `S`, `mass`, `adv` and `W`. -/
theorem isEquilibriumStrategy_iff (hS : ∀ x ∈ S, ∀ y ∈ S, x + y ∈ S)
    (hmass : ∀ x ∈ S, 0 < mass x) (hadv : ∀ x, adv x x = 0) (W : Submodule ℝ V)
    (hW : ∀ O ∈ S, IsUnbeatable S adv O ↔ O ∈ W) {n : ℕ} (hn : 2 ≤ n) (x : V) :
    IsEquilibriumStrategy S mass adv n x ↔ x ∈ S ∧ x ∈ W := by
  constructor
  · rintro ⟨σ, hσ, k, rfl⟩
    exact ⟨(σ k).2, (isNash_iff_forall_mem hS hmass hadv W hW hn σ).mp hσ k⟩
  · rintro ⟨hxS, hxW⟩
    refine ⟨fun _ ↦ ⟨x, hxS⟩, ?_, ⟨0, by omega⟩, rfl⟩
    exact (isNash_iff_forall_mem hS hmass hadv W hW hn _).mpr fun _ ↦ hxW

/-- **Sums of equilibrium strategies of a population contest.** Under the assumptions of
`isEquilibriumStrategy_iff`, the sum of a nonempty finite family of equilibrium strategies is
an equilibrium strategy.

Source: Menden-Deuer, Rowlett, Nursultanov, Collins and Rynearson, PLoS ONE 16(8) (2021)
e0254799, Theorem 1 ("the sum of two or more equilibrium strategies is an equilibrium
strategy", for their two models); stated and derived here for any such `S`, `mass`, `adv`
and `W`. -/
theorem IsEquilibriumStrategy.sum (hS : ∀ x ∈ S, ∀ y ∈ S, x + y ∈ S)
    (hmass : ∀ x ∈ S, 0 < mass x) (hadv : ∀ x, adv x x = 0) (W : Submodule ℝ V)
    (hW : ∀ O ∈ S, IsUnbeatable S adv O ↔ O ∈ W) {n : ℕ} (hn : 2 ≤ n) {ι : Type*}
    {s : Finset ι} (hs : s.Nonempty) {x : ι → V}
    (hx : ∀ i ∈ s, IsEquilibriumStrategy S mass adv n (x i)) :
    IsEquilibriumStrategy S mass adv n (∑ i ∈ s, x i) := by
  simp only [isEquilibriumStrategy_iff hS hmass hadv W hW hn] at hx ⊢
  exact sum_induction_nonempty _ (fun y ↦ y ∈ S ∧ y ∈ W)
    (fun a b ha hb ↦ ⟨hS a ha.1 b hb.1, W.add_mem ha.2 hb.2⟩) hs hx

end PopulationContest

end MathlibExt.GameTheory
