/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.AffineCongestionGame

import Mathlib.Data.Fintype.Sum

@[expose] public section

/-! # Coarse correlated equilibria and tightness of the price of anarchy 5/2

`MathlibExt.GameTheory.AffineCongestionGame` shows that atomic congestion games with affine
delays `aₑ n + bₑ`, `aₑ, bₑ ≥ 0`, are `(5/3, 1/3)`-smooth, so that pure Nash equilibria cost
at most `5/2` times every profile, and no-regret play does as well up to the finite-horizon
error term of the extension theorem. With the extension theorem
`NoRegretDynamics.IsSmooth.expected_socialCost_le`, the same bound holds for the expected social
cost of every coarse correlated equilibrium, up to the additive approximation term.

The bound is attained by the lower-bound instance of Christodoulou and Koutsoupias (2005,
Theorem 2) with three players (Awerbuch, Azar and Epstein give an independent lower bound with a
different, four-player instance, their Theorem 3.5): resources `inl j` and `inr j` for
`j : Fin 3`, delay
`k` on a resource used by `k` players, and for player `i` the strategies `{inl i, inr i}` and
`{inl (i + 1), inl (i + 2), inr (i + 1)}`. When every player takes its second strategy each pays
`5`, and no deviation helps; when every player takes its first, each pays `2`, the optimum.

## Main results

* `AffineCongestionGame.expected_socialCost_le_of_isCoarseCorrelatedEq`: price of anarchy `5/2`
  for coarse correlated equilibria (Roughgarden 2015, Example 2.5 with Theorem 3.2, extended
  to an additive `ε`).
* `AffineCongestionGame.tightGame`, `AffineCongestionGame.isPureNash_tightGame`,
  `AffineCongestionGame.socialCost_tightGame_false_le`,
  `AffineCongestionGame.tightGame_isPureNash_and_socialCost_eq`: the bound `5/2` is attained,
  already at a pure Nash equilibrium (a point-mass coarse correlated equilibrium).

## References

* G. Christodoulou and E. Koutsoupias, "The price of anarchy of finite congestion games",
  STOC 2005, 67–73, Theorem 2.
* B. Awerbuch, Y. Azar and A. Epstein, "The price of routing unsplittable flow", STOC 2005,
  57–66.
* T. Roughgarden, "Intrinsic robustness of the price of anarchy", J. ACM 62(5) (2015),
  Article 32, Example 2.5 and Theorem 3.2.
-/

namespace MathlibExt.GameTheory.AffineCongestionGame

open Finset MathlibExt.GameTheory.PotentialGame MathlibExt.GameTheory.NoRegretDynamics

section CCE

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*} [∀ i, Fintype (S i)]
  {R : Type*} [DecidableEq R] (G : CongestionGame ι R S)

/-- **Price of anarchy `5/2` for coarse correlated equilibria** (Roughgarden 2015, Example 2.5
with Theorem 3.2, extended to an additive `ε`): with finitely many resources and delays
`aₑ n + bₑ`, `aₑ, bₑ ≥ 0`, the expected social cost of an
`ε`-coarse correlated equilibrium `σ` is at most `5/2 C(t) + 3/2 |ι| ε` for every profile `t`;
for `ε = 0` it is at most `5/2` times the social cost of every profile. -/
theorem expected_socialCost_le_of_isCoarseCorrelatedEq [Finite R] {a b : R → ℝ}
    (ha : ∀ e, 0 ≤ a e) (hb : ∀ e, 0 ≤ b e) (hdelay : ∀ e n, G.delay e n = a e * n + b e)
    {σ : (∀ i, S i) → ℝ} {ε : ℝ} (hσ : IsCoarseCorrelatedEq G.cost σ ε) (t : ∀ i, S i) :
    ∑ s, σ s * socialCost G.cost s ≤
      5 / 2 * socialCost G.cost t + 3 / 2 * (Fintype.card ι * ε) := by
  have h := (isSmooth_of_affine G ha hb hdelay).expected_socialCost_le hσ t
  linarith

end CCE

section Tight

/-- The lower-bound instance of Christodoulou and Koutsoupias (2005, Theorem 2) with three
players: player `i`'s strategy `false` uses `inl i` and `inr i`, its
strategy `true` uses `inl (i + 1)`, `inl (i + 2)` and `inr (i + 1)`, and a resource used by `k`
players costs each of them `k`. -/
noncomputable def tightGame : CongestionGame (Fin 3) (Fin 3 ⊕ Fin 3) (fun _ => Bool) where
  uses i b := if b then {.inl (i + 1), .inl (i + 2), .inr (i + 1)} else {.inl i, .inr i}
  delay _ k := k

private theorem load_true_inl :
    ∀ e : Fin 3, tightGame.load (fun _ => true) (.inl e) = 2 := by
  decide

private theorem load_true_inr :
    ∀ e : Fin 3, tightGame.load (fun _ => true) (.inr e) = 1 := by
  decide

private theorem load_false_inl :
    ∀ e : Fin 3, tightGame.load (fun _ => false) (.inl e) = 1 := by
  decide

private theorem load_false_inr :
    ∀ e : Fin 3, tightGame.load (fun _ => false) (.inr e) = 1 := by
  decide

private theorem load_dev_inl :
    ∀ i : Fin 3,
      tightGame.load (Function.update (fun _ => true) i false) (.inl i) = 3 := by
  decide

private theorem load_dev_inr :
    ∀ i : Fin 3,
      tightGame.load (Function.update (fun _ => true) i false) (.inr i) = 2 := by
  decide

private theorem card_uses_false : ∀ i : Fin 3, (tightGame.uses i false).card = 2 := by
  decide

private theorem card_uses_true : ∀ i : Fin 3, (tightGame.uses i true).card = 3 := by
  decide

private theorem mem_true_head :
    ∀ i : Fin 3,
      (.inl (i + 1) : Fin 3 ⊕ Fin 3) ∉ ({.inl (i + 2), .inr (i + 1)} : Finset _) := by
  decide

private theorem delay_eq (e : Fin 3 ⊕ Fin 3) (n : ℕ) : tightGame.delay e n = (n : ℝ) := rfl

private theorem cost_true (i : Fin 3) : tightGame.cost i (fun _ => true) = 5 := by
  have huses : tightGame.uses i true = {.inl (i + 1), .inl (i + 2), .inr (i + 1)} := rfl
  have hmem2 : (.inl (i + 2) : Fin 3 ⊕ Fin 3) ∉ ({.inr (i + 1)} : Finset _) := by simp
  unfold CongestionGame.cost
  rw [huses, sum_insert (mem_true_head i), sum_insert hmem2, sum_singleton]
  simp only [load_true_inl, load_true_inr, delay_eq]
  norm_num

private theorem cost_false (i : Fin 3) : tightGame.cost i (fun _ => false) = 2 := by
  have huses : tightGame.uses i false = {.inl i, .inr i} := rfl
  have hmem : (.inl i : Fin 3 ⊕ Fin 3) ∉ ({.inr i} : Finset _) := by simp
  unfold CongestionGame.cost
  rw [huses, sum_insert hmem, sum_singleton]
  simp only [load_false_inl, load_false_inr, delay_eq]
  norm_num

private theorem cost_dev_false (i : Fin 3) :
    tightGame.cost i (Function.update (fun _ => true) i false) = 5 := by
  have hupd : Function.update (fun _ => true) i false i = false :=
    Function.update_self i false (fun _ => true)
  have huses : tightGame.uses i (Function.update (fun _ => true) i false i) =
      {.inl i, .inr i} := by
    rw [hupd]
    rfl
  have hmem : (.inl i : Fin 3 ⊕ Fin 3) ∉ ({.inr i} : Finset _) := by simp
  unfold CongestionGame.cost
  rw [huses, sum_insert hmem, sum_singleton, load_dev_inl, load_dev_inr]
  simp only [delay_eq]
  norm_num

private theorem socialCost_eq_sum_sq (s : Fin 3 → Bool) :
    socialCost tightGame.cost s = ∑ e, (tightGame.load s e : ℝ) ^ 2 := by
  have h := sum_sum_uses (fun i => tightGame.uses i (s i))
    (fun e => (tightGame.load s e : ℝ))
  unfold socialCost CongestionGame.cost
  simp only [delay_eq]
  rw [h]
  refine sum_congr rfl fun e _ => ?_
  change (tightGame.load s e : ℝ) * (tightGame.load s e : ℝ) =
    (tightGame.load s e : ℝ) ^ 2
  ring

private theorem sum_load_eq (s : Fin 3 → Bool) :
    ∑ e, (tightGame.load s e : ℝ) = ∑ i, ((tightGame.uses i (s i)).card : ℝ) := by
  have h := sum_sum_uses (fun i => tightGame.uses i (s i)) (fun _ => (1 : ℝ))
  simp only [sum_const, nsmul_eq_mul, mul_one] at h
  exact h.symm

private theorem card_uses_ge_two (i : Fin 3) (b : Bool) : 2 ≤ (tightGame.uses i b).card := by
  cases b
  · rw [card_uses_false]
  · rw [card_uses_true]; norm_num

private theorem sum_load_ge_six (s : Fin 3 → Bool) :
    (6 : ℝ) ≤ ∑ e, (tightGame.load s e : ℝ) := by
  rw [sum_load_eq]
  have h6 : (∑ _i : Fin 3, (2 : ℝ)) = 6 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    norm_num
  rw [← h6]
  refine sum_le_sum fun i _ => ?_
  exact_mod_cast card_uses_ge_two i (s i)

private theorem sq_ge_self (n : ℕ) : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
  cases n with
  | zero => norm_num
  | succ k =>
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    push_cast
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ (k : ℝ) + 1 by linarith) hk]

/-- Every player taking strategy `true` is a pure Nash equilibrium of `tightGame`. -/
theorem isPureNash_tightGame : IsPureNash tightGame.cost fun _ => true := by
  intro i a
  cases a
  · rw [cost_true, cost_dev_false]
  · rw [Function.update_eq_self]

/-- When every player takes strategy `true`, the social cost of `tightGame` is `15`. -/
theorem socialCost_tightGame_true : socialCost tightGame.cost (fun _ => true) = 15 := by
  unfold socialCost
  simp only [cost_true]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  norm_num

/-- When every player takes strategy `false`, the social cost of `tightGame` is `6`. -/
theorem socialCost_tightGame_false : socialCost tightGame.cost (fun _ => false) = 6 := by
  unfold socialCost
  simp only [cost_false]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  norm_num

/-- Every player taking strategy `false` is an optimal profile of `tightGame`. -/
theorem socialCost_tightGame_false_le (t : Fin 3 → Bool) :
    socialCost tightGame.cost (fun _ => false) ≤ socialCost tightGame.cost t := by
  rw [socialCost_tightGame_false, socialCost_eq_sum_sq]
  exact (sum_load_ge_six t).trans (sum_le_sum fun e _ => sq_ge_self _)

/-- **The price of anarchy `5/2` is attained**: a pure Nash equilibrium of `tightGame` costs
exactly `5/2` times the optimum. -/
theorem tightGame_isPureNash_and_socialCost_eq :
    IsPureNash tightGame.cost (fun _ => true) ∧
      (∀ t, socialCost tightGame.cost (fun _ => false) ≤ socialCost tightGame.cost t) ∧
      socialCost tightGame.cost (fun _ => true) =
        5 / 2 * socialCost tightGame.cost (fun _ => false) := by
  refine ⟨isPureNash_tightGame, socialCost_tightGame_false_le, ?_⟩
  rw [socialCost_tightGame_true, socialCost_tightGame_false]
  norm_num

end Tight

end MathlibExt.GameTheory.AffineCongestionGame
