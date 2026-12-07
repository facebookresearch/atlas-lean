/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.StrategicGame
public import MathlibExt.Analysis.SpecificLimits.DiscountedSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Discounted repetition with observed actions

At a date the players move simultaneously. Before the next date the whole action profile
is publicly observed. A pure strategy specifies an action at every finite public history,
including histories the profile does not reach. There are no private signals or public coins.

Payoffs are normalized discounted sums of the actual continuation play. A bounded stage payoff
and a common discount in `[0,1)` control the effect of changing play arbitrarily far in the
future. At discount zero we compare continuations from their own time origins.

Source: M. Osborne and A. Rubinstein, *A Course in Game Theory* (MIT Press, 1994), §8.3,
Definition 137.1 and the discounting criterion; §8.9, Lemma 153.1.
-/

@[expose] public section

namespace MathlibExt.GameTheory.DiscountedRepeatedGame

open MathlibExt.DiscountedSum

/-- Actions chosen simultaneously at one stage. -/
abbrev Joint {ι : Type*} (A : ι → Type*) := ∀ i, A i

/-- Public histories contain past joint actions, newest first. The empty list is the root. -/
abbrev History {ι : Type*} (A : ι → Type*) := List (Joint A)

/-- A pure profile prescribes a simultaneous move at every public history. -/
abbrev Policy {ι : Type*} (A : ι → Type*) := History A → Joint A

variable {ι : Type*} {A : ι → Type*}

/-- History reached after `n` further dates of play starting at `h`. -/
def historyAt (σ : Policy A) (h : History A) : ℕ → History A
  | 0 => h
  | n + 1 => historyAt σ (σ h :: h) n

/-- Actual normalized continuation payoff, meaningful for bounded payoffs and `0 ≤ δ < 1`. -/
noncomputable def value (G : StrategicGame ι A) (δ : ℝ) (σ : Policy A) (h : History A)
    (i : ι) : ℝ :=
  (1 - δ) * discountedValue δ (fun n => G.payoff i (σ (historyAt σ h n)))

/-- Replace one player's entire contingent plan, without changing any other player's action. -/
noncomputable def deviate [DecidableEq ι] (σ : Policy A) (i : ι) (f : History A → A i) :
    Policy A := fun h => Function.update (σ h) i (f h)

/-- No full unilateral continuation plan gives a higher payoff after any history. -/
def IsSubgamePerfect [DecidableEq ι] (G : StrategicGame ι A) (δ : ℝ) (σ : Policy A) : Prop :=
  ∀ (h : History A) (i : ι) (f : History A → A i),
    value G δ (deviate σ i f) h i ≤ value G δ σ h i

/-- At every public history, for every player and alternative action, taking that action once
and then resuming the prescribed policy at the resulting history gives the player no more
than following the policy from the original history. -/
def OneShot [DecidableEq ι] (G : StrategicGame ι A) (δ : ℝ) (σ : Policy A) : Prop :=
  ∀ (h : History A) (i : ι) (a : A i),
    let b := Function.update (σ h) i a
    (1 - δ) * G.payoff i b + δ * value G δ σ (b :: h) i ≤ value G δ σ h i

/-- If `0 ≤ δ < 1` and `|G.payoff i a| ≤ M` for every joint action `a`, player `i`'s value
at `h` is the weighted current payoff `(1 - δ) * G.payoff i (σ h)` plus `δ` times that
player's value after the joint move `σ h`. -/
theorem value_rec (G : StrategicGame ι A) {δ M : ℝ} (hδ : 0 ≤ δ) (h1 : δ < 1)
    (σ : Policy A) (h : History A) (i : ι) (hb : ∀ a, |G.payoff i a| ≤ M) :
    value G δ σ h i = (1 - δ) * G.payoff i (σ h) + δ * value G δ σ (σ h :: h) i := by
  let r := fun n => G.payoff i (σ (historyAt σ h n))
  let s := fun n => G.payoff i (σ (historyAt σ (σ h :: h) n))
  have hs := summable_discounted hδ h1 (fun n => hb (σ (historyAt σ h n)))
  have ht (n : ℕ) : δ ^ (n + 1) * r (n + 1) = δ * (δ ^ n * s n) := by
    change δ ^ (n + 1) * s n = _
    rw [pow_succ]
    ring
  change (1 - δ) * (∑' n, δ ^ n * r n) =
    (1 - δ) * r 0 + δ * ((1 - δ) * ∑' n, δ ^ n * s n)
  have hsum : Summable (fun n => δ ^ n * r n) := hs
  rw [hsum.tsum_eq_zero_add, pow_zero, one_mul, tsum_congr ht, tsum_mul_left]
  ring

/-- For `0 ≤ δ < 1`, if `|G.payoff i a| ≤ M` for every joint action `a`, player `i`'s
normalized continuation payoff has absolute value at most `M` after every history. -/
theorem abs_value_le (G : StrategicGame ι A) {δ M : ℝ} (hδ : 0 ≤ δ) (h1 : δ < 1)
    (σ : Policy A) (h : History A) (i : ι) (hb : ∀ a, |G.payoff i a| ≤ M) :
    |value G δ σ h i| ≤ M := by
  have ht := abs_discountedValue_sub_truncatedValue_le hδ h1
    (fun n => hb (σ (historyAt σ h n))) 0
  simp only [truncatedValue, Finset.range_zero, Finset.sum_empty, sub_zero, pow_zero, mul_one]
    at ht
  rw [value, abs_mul, abs_of_pos (sub_pos.mpr h1), mul_comm]
  exact (le_div_iff₀ (sub_pos.mpr h1)).mp ht

private theorem same_play_of_length {σ τ : Policy A} {h : History A}
    (heq : ∀ k : History A, h.length ≤ k.length → τ k = σ k) (n : ℕ) :
    τ (historyAt τ h n) = σ (historyAt σ h n) := by
  induction n generalizing h with
  | zero => exact heq h le_rfl
  | succ n ih =>
    simp only [historyAt, heq h le_rfl]
    apply ih
    intro k hk
    apply heq
    simp only [List.length_cons] at hk
    omega

private theorem value_eq_of_length (G : StrategicGame ι A) (δ : ℝ) {σ τ : Policy A}
    {h : History A} (i : ι) (heq : ∀ k : History A, h.length ≤ k.length → τ k = σ k) :
    value G δ τ h i = value G δ σ h i := by
  unfold value discountedValue
  congr 1
  exact tsum_congr fun n => congrArg (fun b => δ ^ n * G.payoff i b) (same_play_of_length heq n)

/-- For `0 ≤ δ < 1`, if `|G.payoff i a| ≤ M` for every player `i` and joint action `a`,
a subgame-perfect policy passes the one-shot test at every public history. -/
theorem IsSubgamePerfect.oneShot [DecidableEq ι] {G : StrategicGame ι A} {δ M : ℝ}
    (hδ : 0 ≤ δ) (h1 : δ < 1) (hb : ∀ i a, |G.payoff i a| ≤ M) {σ : Policy A}
    (hs : IsSubgamePerfect G δ σ) : OneShot G δ σ := by
  classical
  intro h i a
  let f : History A → A i := fun k => if k.length = h.length then a else σ k i
  let b := Function.update (σ h) i a
  have hh : deviate σ i f h = b := by simp only [deviate, f, ite_eq_left rfl, b]
  have hnext : value G δ (deviate σ i f) (b :: h) i = value G δ σ (b :: h) i := by
    apply value_eq_of_length
    intro k hk
    have hn : k.length ≠ h.length := by
      simp only [List.length_cons] at hk
      omega
    simp only [deviate, f, ite_eq_right hn, Function.update_eq_self]
  have hfull := hs h i f
  rw [value_rec G hδ h1 (deviate σ i f) h i (hb i), hh, hnext] at hfull
  exact hfull

private theorem gain_bound [DecidableEq ι] {G : StrategicGame ι A} {δ M : ℝ}
    (hδ : 0 ≤ δ) (h1 : δ < 1) (hb : ∀ i a, |G.payoff i a| ≤ M) {σ : Policy A}
    (hs : OneShot G δ σ) (i : ι) (f : History A → A i) (n : ℕ) (h : History A) :
    value G δ (deviate σ i f) h i - value G δ σ h i ≤ δ ^ n * (2 * M) := by
  induction n generalizing h with
  | zero =>
    have hx := (abs_le.mp (abs_value_le G hδ h1 (deviate σ i f) h i (hb i))).2
    have hy := (abs_le.mp (abs_value_le G hδ h1 σ h i (hb i))).1
    simpa only [pow_zero, one_mul] using (show _ ≤ 2 * M by linarith)
  | succ n ih =>
    let b := deviate σ i f h
    have hone : (1 - δ) * G.payoff i b + δ * value G δ σ (b :: h) i ≤ value G δ σ h i :=
      hs h i (f h)
    have ht := mul_le_mul_of_nonneg_left (ih (b :: h)) hδ
    rw [value_rec G hδ h1 (deviate σ i f) h i (hb i)]
    change (1 - δ) * G.payoff i b + δ * value G δ (deviate σ i f) (b :: h) i -
      value G δ σ h i ≤ δ ^ (n + 1) * (2 * M)
    rw [pow_succ]
    linarith only [hone, ht]

/-- **One-shot deviation principle.** In a perfectly monitored repeated game with bounded
stage utilities and `0 ≤ δ < 1`, checking one action change at each finite public history is
equivalent to subgame perfection against arbitrary pure history-dependent deviations.
Source: Osborne and Rubinstein, *A Course in Game Theory* (1994), Lemma 153.1. -/
theorem isSubgamePerfect_iff_oneShot [DecidableEq ι] (G : StrategicGame ι A) {δ M : ℝ}
    (hδ : 0 ≤ δ) (h1 : δ < 1) (hb : ∀ i a, |G.payoff i a| ≤ M) (σ : Policy A) :
    IsSubgamePerfect G δ σ ↔ OneShot G δ σ := by
  refine ⟨fun hs => hs.oneShot hδ h1 hb, ?_⟩
  intro hs h i f
  have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one hδ h1).mul_const (2 * M)
  have le := ge_of_tendsto lim (Filter.Eventually.of_forall
    (fun n => gain_bound hδ h1 hb hs i f n h))
  linarith

/-- Suppose `0 ≤ δ < 1` and `|G.payoff i a| ≤ M` for every joint action `a`. If player `i`'s
realized payoffs from the two continuations agree at every date `t < n`, the absolute
difference between that player's normalized values is at most `2 * M * δ ^ n`. -/
theorem abs_value_sub_le_of_prefix (G : StrategicGame ι A) {δ M : ℝ} (hδ : 0 ≤ δ) (h1 : δ < 1)
    (σ τ : Policy A) (h k : History A) (i : ι) (hb : ∀ a, |G.payoff i a| ≤ M) (n : ℕ)
    (heq : ∀ t < n, G.payoff i (σ (historyAt σ h t)) = G.payoff i (τ (historyAt τ k t))) :
    |value G δ σ h i - value G δ τ k i| ≤ 2 * M * δ ^ n := by
  let r := fun t => G.payoff i (σ (historyAt σ h t))
  let s := fun t => G.payoff i (τ (historyAt τ k t))
  have he : truncatedValue δ r n = truncatedValue δ s n :=
    Finset.sum_congr rfl fun t ht => congrArg (fun y => δ ^ t * y) (heq t (Finset.mem_range.mp ht))
  have hr := abs_discountedValue_sub_truncatedValue_le hδ h1
    (fun t => hb (σ (historyAt σ h t))) n
  have hs := abs_discountedValue_sub_truncatedValue_le hδ h1
    (fun t => hb (τ (historyAt τ k t))) n
  change |discountedValue δ r - truncatedValue δ r n| ≤ _ at hr
  change |discountedValue δ s - truncatedValue δ s n| ≤ _ at hs
  rw [← he, abs_sub_comm] at hs
  have hsum := (abs_sub_le (discountedValue δ r) (truncatedValue δ r n)
    (discountedValue δ s)).trans (add_le_add hr hs)
  change |(1 - δ) * discountedValue δ r - (1 - δ) * discountedValue δ s| ≤ _
  rw [← mul_sub, abs_mul, abs_of_pos (sub_pos.mpr h1)]
  calc
    _ ≤ (1 - δ) * (M * δ ^ n / (1 - δ) + M * δ ^ n / (1 - δ)) :=
      mul_le_mul_of_nonneg_left hsum (sub_nonneg.mpr h1.le)
    _ = 2 * M * δ ^ n := by field_simp; ring

end MathlibExt.GameTheory.DiscountedRepeatedGame
