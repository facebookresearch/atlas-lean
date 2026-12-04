/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.RegretMatching
public import MathlibExt.GameTheory.PriceOfAnarchy

/-!
# Regret matching: the rule as a mixed action, inertia, and non-vacuity

Hart and Mas-Colell's regret matching (*A simple adaptive procedure leading to correlated
equilibrium*, Econometrica 68 (2000), (2.2)) is `RegretMatchingWanted.regretMatching`, and their
Main Theorem is `RegretMatchingWanted.regretMatching_tendsto_correlatedEq`. This file proves the
facts needed to read the rule and the theorem.

## Main results

* `sum_regretMatching`: the weights always add up to `1`.
* `regretMatching_nonneg`: if player `i`'s own costs satisfy `|cost i s| ≤ M` and
  `μ > 2 M (|Sᵢ| - 1)` (footnote 5), every weight of player `i` is nonnegative, so the rule is a
  mixed action.
* `regretMatching_of_nonpos`: with no positive conditional regret from the last action, the rule
  repeats that action with probability `1`.
* `regretMatching_last_pos`: under the same bound the last action is repeated with positive
  probability.
* `regret_eq_sum_condRegret`: the total external regret against `a` is the sum over `j` of the
  total conditional regrets for `j → a`; hence no conditional regret implies no external regret
  (`regret_nonpos_of_condRegret_nonpos`), and with two actions the two coincide
  (`regret_eq_condRegret_of_card_eq_two`).
* `nonempty_setOf_isCorrelatedEq`: every finite game with nonempty action sets has a correlated
  equilibrium (from the existing Nash-to-correlated API), so the Main Theorem's conclusion is not
  trivially true;
  `regretMatching_eventually_near_correlatedEq`: almost surely, for every `δ > 0`, the empirical
  distribution is eventually within `δ` of some correlated equilibrium (which may change with
  time: no convergence to a specified one is claimed).
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.GameTheory.RegretMatchingRule

open Finset
open MathlibExt.GameTheory.NoRegretDynamics (regret)
open MathlibExt.GameTheory.CorrelatedEquilibrium (condRegret switchGain)
open MathlibExt.GameTheory.RegretMatchingWanted (regretMatching)

section General

variable {ι : Type*} [DecidableEq ι] {S : ι → Type*} [∀ i, Fintype (S i)]
  [∀ i, DecidableEq (S i)]

/-- **The regret-matching weights add up to `1`**, for every `μ` and every history. -/
theorem sum_regretMatching (cost : ι → (∀ i, S i) → ℝ) (μ : ℝ) {t : ℕ}
    (h : Fin (t + 1) → ∀ i, S i) (i : ι) : ∑ k, regretMatching cost μ h i k = 1 := by
  rw [← Finset.add_sum_erase _ _ (mem_univ (h (Fin.last t) i))]
  have : ∀ k ∈ univ.erase (h (Fin.last t) i), regretMatching cost μ h i k =
      max (condRegret cost h i (h (Fin.last t) i) k / (t + 1)) 0 / μ := by
    intro k hk
    simp only [regretMatching]
    rw [ite_eq_right (ne_of_mem_erase hk)]
  rw [sum_congr rfl this]
  have hj : regretMatching cost μ h i (h (Fin.last t) i) = 1 - ∑ l ∈ univ.erase (h (Fin.last t) i),
      max (condRegret cost h i (h (Fin.last t) i) l / (t + 1)) 0 / μ := by
    unfold regretMatching
    rw [ite_eq_left rfl]
  rw [hj, sub_add_cancel]

/-- **No positive regret: repeat.** If no conditional regret from the last action `j` is
positive, regret matching plays `j` again with probability `1` and every other action with
probability `0`, for every `μ`. -/
theorem regretMatching_of_nonpos (cost : ι → (∀ i, S i) → ℝ) (μ : ℝ) {t : ℕ}
    (h : Fin (t + 1) → ∀ i, S i) (i : ι)
    (hnp : ∀ l, condRegret cost h i (h (Fin.last t) i) l ≤ 0) (k : S i) :
    regretMatching cost μ h i k = if k = h (Fin.last t) i then 1 else 0 := by
  have hz : ∀ l, max (condRegret cost h i (h (Fin.last t) i) l / (t + 1)) 0 = 0 := fun l =>
    max_eq_right ((div_le_iff₀ (by positivity)).2 (by simpa using hnp l))
  unfold regretMatching
  split_ifs <;> simp [hz]

omit [∀ i, Fintype (S i)] in
/-- Every one-switch gain of player `i` is at most `2 M` when player `i`'s own costs lie in
`[-M, M]`; the other players' costs are unrestricted. -/
theorem switchGain_le {cost : ι → (∀ i, S i) → ℝ} {M : ℝ} {i : ι} (hM : ∀ s, |cost i s| ≤ M)
    (j k : S i) (s : ∀ i, S i) : switchGain cost i j k s ≤ 2 * M := by
  unfold switchGain
  have h1 := hM s
  have h2 := hM (Function.update s i k)
  split_ifs
  · linarith [le_abs_self (cost i s), neg_abs_le (cost i (Function.update s i k))]
  · linarith [abs_nonneg (cost i s)]

/-- The switching mass of player `i`'s regret matching is at most `(|Sᵢ| - 1) · 2M / μ` when
player `i`'s own costs lie in `[-M, M]` and `μ > 0`. -/
private lemma switchMass_le {cost : ι → (∀ i, S i) → ℝ} {M μ : ℝ} {i : ι}
    (hM : ∀ s, |cost i s| ≤ M) (hμ0 : 0 < μ) (hcard : 1 ≤ Fintype.card (S i))
    {t : ℕ} (h : Fin (t + 1) → ∀ i, S i) :
    ∑ l ∈ univ.erase (h (Fin.last t) i),
        max (condRegret cost h i (h (Fin.last t) i) l / (t + 1)) 0 / μ ≤
      ((Fintype.card (S i) : ℝ) - 1) * (2 * M / μ) := by
  set j := h (Fin.last t) i
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM (h 0))
  have ht : (0 : ℝ) < t + 1 := by positivity
  have hD : ∀ l, max (condRegret cost h i j l / (t + 1)) 0 ≤ 2 * M := by
    intro l
    refine max_le ?_ (by linarith)
    rw [div_le_iff₀ ht]
    have : condRegret cost h i j l ≤ ∑ _s : Fin (t + 1), 2 * M :=
      sum_le_sum fun s _ => switchGain_le hM j l (h s)
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    push_cast at this
    linarith
  have := Finset.sum_le_card_nsmul (univ.erase j)
    (fun l => max (condRegret cost h i j l / (t + 1)) 0 / μ) (2 * M / μ)
    (fun l _ => div_le_div_of_nonneg_right (hD l) hμ0.le)
  rw [card_erase_of_mem (mem_univ j), card_univ, nsmul_eq_mul,
    Nat.cast_sub hcard, Nat.cast_one] at this
  exact this

/-- **Footnote 5 of Hart and Mas-Colell** (p. 1130): if player `i`'s own costs satisfy
`|cost i s| ≤ M` for every profile `s` and `μ > 2 M (|Sᵢ| - 1)`, every regret-matching weight of
player `i` is nonnegative, so together with `sum_regretMatching` the weights are a mixed action.
The other players' costs are unrestricted; the Main Theorem
(`RegretMatchingWanted.regretMatching_tendsto_correlatedEq`) instead assumes one bound for all
players. -/
theorem regretMatching_nonneg {cost : ι → (∀ i, S i) → ℝ} {M μ : ℝ} {i : ι}
    (hM : ∀ s, |cost i s| ≤ M) (hμ : 2 * M * ((Fintype.card (S i) : ℝ) - 1) < μ)
    {t : ℕ} (h : Fin (t + 1) → ∀ i, S i) (k : S i) : 0 ≤ regretMatching cost μ h i k := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM (h 0))
  have hcard : 1 ≤ Fintype.card (S i) := Fintype.card_pos_iff.2 ⟨h 0 i⟩
  have hcard' : (1 : ℝ) ≤ Fintype.card (S i) := by exact_mod_cast hcard
  have hμ0 : 0 < μ := lt_of_le_of_lt (by nlinarith) hμ
  have hsum := switchMass_le hM hμ0 hcard h
  unfold regretMatching
  split_ifs with hk
  · have : ((Fintype.card (S i) : ℝ) - 1) * (2 * M / μ) ≤ 1 := by
      rw [mul_div_assoc', div_le_one hμ0]
      linarith
    linarith
  · exact div_nonneg (le_max_right _ _) hμ0.le

/-- **Footnote 5 gives positive inertia**: if player `i`'s own costs satisfy `|cost i s| ≤ M` for
every profile `s` and `μ > 2 M (|Sᵢ| - 1)`, player `i`'s regret matching repeats its last action
with positive probability. The other players' costs are unrestricted. -/
theorem regretMatching_last_pos {cost : ι → (∀ i, S i) → ℝ} {M μ : ℝ} {i : ι}
    (hM : ∀ s, |cost i s| ≤ M) (hμ : 2 * M * ((Fintype.card (S i) : ℝ) - 1) < μ)
    {t : ℕ} (h : Fin (t + 1) → ∀ i, S i) :
    0 < regretMatching cost μ h i (h (Fin.last t) i) := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM (h 0))
  have hcard : 1 ≤ Fintype.card (S i) := Fintype.card_pos_iff.2 ⟨h 0 i⟩
  have hcard' : (1 : ℝ) ≤ Fintype.card (S i) := by exact_mod_cast hcard
  have hμ0 : 0 < μ := lt_of_le_of_lt (by nlinarith) hμ
  have hsum := switchMass_le hM hμ0 hcard h
  have hlt : ((Fintype.card (S i) : ℝ) - 1) * (2 * M / μ) < 1 := by
    rw [mul_div_assoc', div_lt_one hμ0]
    linarith
  unfold regretMatching
  rw [ite_eq_left rfl]
  linarith

/-- **External regret is the sum of conditional regrets**: for every history of `T` rounds, player
and comparator `a`, the total regret against always playing `a` equals `∑_j condRegret(j, a)`,
summed over all actions `j` of the player. The terms for actions never played are `0`, and so is
the term `j = a` (`condRegret_self`). These are totals; for `T > 0` the averages are
`condRegret / T`. -/
theorem regret_eq_sum_condRegret (cost : ι → (∀ i, S i) → ℝ) {T : ℕ}
    (play : Fin T → ∀ i, S i) (i : ι) (a : S i) :
    regret cost play i a = ∑ j, condRegret cost play i j a := by
  simp only [regret, condRegret]
  rw [Finset.sum_comm, ← sum_sub_distrib]
  refine sum_congr rfl fun t _ => ?_
  simp only [switchGain]
  rw [Finset.sum_ite_eq]
  simp

omit [∀ i, Fintype (S i)] in
/-- The conditional regret for switching from an action to itself is `0`. -/
theorem condRegret_self (cost : ι → (∀ i, S i) → ℝ) {T : ℕ} (play : Fin T → ∀ i, S i) (i : ι)
    (j : S i) : condRegret cost play i j j = 0 := by
  refine sum_eq_zero fun t _ => ?_
  simp only [switchGain]
  split_ifs with h
  · rw [← h, Function.update_eq_self, sub_self]
  · rfl

/-- **With two actions, external and conditional regret coincide**: if player `i` has exactly
two actions `j ≠ a`, the total regret against always playing `a` is the total conditional regret
for `j → a`. Nonpositive conditional regrets give nonpositive external regrets for any number of
actions (`regret_nonpos_of_condRegret_nonpos`); the converse can fail only for a player with at
least three actions. -/
theorem regret_eq_condRegret_of_card_eq_two (cost : ι → (∀ i, S i) → ℝ) {T : ℕ}
    (play : Fin T → ∀ i, S i) {i : ι} (hcard : Fintype.card (S i) = 2) {j a : S i}
    (hja : j ≠ a) : regret cost play i a = condRegret cost play i j a := by
  have huniv : (univ : Finset (S i)) = {j, a} := by
    symm
    refine eq_of_subset_of_card_le (subset_univ _) ?_
    rw [card_univ, hcard, card_pair hja]
  rw [regret_eq_sum_condRegret, huniv, sum_pair hja, condRegret_self, add_zero]

omit [∀ i, Fintype (S i)] in
/-- No positive conditional regret implies no positive external regret. The converse can fail for
a player with three actions (`regret_eq_condRegret_of_card_eq_two` rules this out for two). -/
theorem regret_nonpos_of_condRegret_nonpos [∀ i, Finite (S i)] {cost : ι → (∀ i, S i) → ℝ}
    {T : ℕ} {play : Fin T → ∀ i, S i} {i : ι} (h : ∀ j k, condRegret cost play i j k ≤ 0)
    (a : S i) : regret cost play i a ≤ 0 := by
  let : ∀ i, Fintype (S i) := fun i => Fintype.ofFinite (S i)
  rw [regret_eq_sum_condRegret]
  exact sum_nonpos fun j _ => h j a

end General


section Existence

open MeasureTheory Filter Topology
open MathlibExt.GameTheory.CorrelatedEquilibrium (IsCorrelatedEq)
open MathlibExt.GameTheory.NoRegretDynamics (empirical)
open MathlibExt.GameTheory.BlackwellApproachabilityWanted (historySigma)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*} [∀ i, Fintype (S i)]
  [∀ i, DecidableEq (S i)]

/-- **Correlated equilibria exist** in every finite game with nonempty action sets: by Nash's
theorem there is a mixed Nash equilibrium (`PriceOfAnarchy.mixedNashEquilibria_nonempty`), and
mixed Nash equilibria are correlated equilibria
(`PriceOfAnarchy.mixedNashEquilibria_subset_correlatedEquilibria`). So the conclusion of
`regretMatching_tendsto_correlatedEq` is not trivially true, as it would be for an empty set
(whose `Metric.infDist` is `0`). This says nothing about whether a process satisfying its
conditional-law hypothesis exists. -/
theorem nonempty_setOf_isCorrelatedEq [∀ i, Nonempty (S i)] (cost : ι → (∀ i, S i) → ℝ) :
    {ψ | IsCorrelatedEq cost ψ 0}.Nonempty :=
  (PriceOfAnarchy.mixedNashEquilibria_nonempty cost).mono
    (PriceOfAnarchy.mixedNashEquilibria_subset_correlatedEquilibria cost)

/-- **Regret matching, with witnesses** (Hart and Mas-Colell 2000, Main Theorem, read through
`nonempty_setOf_isCorrelatedEq`). Under the hypotheses of `regretMatching_tendsto_correlatedEq`
(one cost bound `M` for all players), almost surely, for every `δ > 0`, from some time on the
empirical distribution of play is within `δ` (in the sup distance on functions from profiles to
`ℝ`) of some correlated equilibrium. The correlated equilibrium may depend on the time; this is
not convergence of play, nor convergence of the empirical distribution to a specified
equilibrium. -/
theorem regretMatching_eventually_near_correlatedEq [∀ i, Nonempty (S i)] {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (cost : ι → (∀ i, S i) → ℝ)
    {M μ : ℝ} (hM : ∀ i s, |cost i s| ≤ M)
    (hμ : ∀ i, 2 * M * ((Fintype.card (S i) : ℝ) - 1) < μ)
    (X : ℕ → Ω → ∀ i, S i) (hX : ∀ t s, MeasurableSet {ω | X t ω = s})
    (hlaw : ∀ t s,
      P[{ω | X (t + 1) ω = s}.indicator (fun _ => (1 : ℝ)) | historySigma X t] =ᵐ[P]
        fun ω => ∏ i, regretMatching cost μ (fun k : Fin (t + 1) => X k ω) i (s i)) :
    ∀ᵐ ω ∂P, ∀ δ > 0, ∀ᶠ T : ℕ in atTop, ∃ ψ, IsCorrelatedEq cost ψ 0 ∧
      dist (empirical (fun k : Fin (T + 1) => X k ω)) ψ < δ := by
  filter_upwards [MathlibExt.GameTheory.RegretMatchingWanted.regretMatching_tendsto_correlatedEq
    cost hM hμ X hX hlaw] with ω hω
  intro δ hδ
  filter_upwards [(tendsto_order.1 hω).2 δ hδ] with T hT
  obtain ⟨ψ, hψ, hd⟩ := (Metric.infDist_lt_iff (nonempty_setOf_isCorrelatedEq cost)).1 hT
  exact ⟨ψ, hψ, hd⟩

end Existence

end MathlibExt.GameTheory.RegretMatchingRule
