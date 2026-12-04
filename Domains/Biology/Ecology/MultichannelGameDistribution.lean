/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.IteratedGameMeanDistribution
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Outcome distributions of multichannel games

Two players repeatedly play `m` games in parallel. In every round each player chooses an action
profile `a : Fin m → Bool` (`true` is cooperation, `C`, and `false` defection, `D`); the outcome of
the round is the outcome of each game, `ω : Fin m → Fin 4`, with the per-game encoding of
`Domains.Biology.Ecology.IteratedGameMeanDistribution`: `0 = CC`, `1 = CD`, `2 = DC`, `3 = DD`, own
action first. A behaviour strategy (`Strategy`) gives, after every history of earlier outcomes read
from the player's own side, a probability vector over the player's action profiles, so a player may
correlate its actions across the games; player II reads the history with `CD` and `DC` exchanged in
every game, so that the same strategy can be used by either player. Two strategies determine the
distribution of the outcome of round `t` (`outcomeDist`). For `m = 1`, `ofSingle` embeds the
strategies of `IteratedGameMeanDistribution`, with the same round distributions
(`outcomeDist_ofSingle`).

Implementation errors (`withErrors`) flip every intended action, in every game, independently with
probability `ε`. A reactive strategy (`reactive`) cooperates in game `k` with a probability that
depends only on the co-player's action profile in the previous round, independently across games.
Against any co-player, its cooperation rate in game `k` in round `t + 1` is the mean of its
cooperation probabilities over the co-player's profile in round `t`
(`coopOne_reactive_succ`), the identity behind Akin's lemma.

## References

* K. Donahue, O. P. Hauser, M. A. Nowak and C. Hilbe, "Evolving cooperation in multichannel games",
  Nature Communications 11 (2020), 3885, Methods, "Multichannel games", Eqs. (6)–(7), and
  Supplementary Note 2, Eqs. (4)–(14), and Supplementary Note 5, Akin's lemma.
  https://doi.org/10.1038/s41467-020-17730-3
-/

@[expose] public section

namespace Domains.Biology.Ecology.MultichannelGameDistribution

open Finset

/- The actions behind a per-game outcome: own action first, `true` for cooperation. -/
def actions : Fin 4 ≃ Bool × Bool where
  toFun := ![(true, true), (true, false), (false, true), (false, false)]
  invFun x := if x.1 then (if x.2 then 0 else 1) else (if x.2 then 2 else 3)
  left_inv x := by fin_cases x <;> rfl
  right_inv x := by rcases x with ⟨_ | _, _ | _⟩ <;> rfl

/- The player's own action profile in an outcome. -/
def own {m : ℕ} (ω : Fin m → Fin 4) : Fin m → Bool := fun k => (actions (ω k)).1

/- The co-player's action profile in an outcome. -/
def other {m : ℕ} (ω : Fin m → Fin 4) : Fin m → Bool := fun k => (actions (ω k)).2

/- An outcome is a pair of action profiles. -/
def outcomeEquiv (m : ℕ) : (Fin m → Fin 4) ≃ (Fin m → Bool) × (Fin m → Bool) where
  toFun ω := (own ω, other ω)
  invFun x k := actions.symm (x.1 k, x.2 k)
  left_inv ω := by
    funext k
    simp [own, other]
  right_inv x := by
    ext k <;> simp [own, other]

/- The outcome seen from the co-player's side: `CD` and `DC` exchanged in every game. -/
def swapView {m : ℕ} (ω : Fin m → Fin 4) : Fin m → Fin 4 := fun k => Equiv.swap 1 2 (ω k)

theorem own_swapView {m : ℕ} (ω : Fin m → Fin 4) : own (swapView ω) = other ω := by
  funext k
  simp only [own, other, swapView]
  generalize ω k = o
  fin_cases o <;> rfl

theorem other_swapView {m : ℕ} (ω : Fin m → Fin 4) : other (swapView ω) = own ω := by
  funext k
  simp only [own, other, swapView]
  generalize ω k = o
  fin_cases o <;> rfl

theorem swapView_swapView {m : ℕ} (ω : Fin m → Fin 4) : swapView (swapView ω) = ω := by
  funext k
  simp [swapView]

/- `swapView` as an involution of the outcomes. -/
def swapEquiv (m : ℕ) : (Fin m → Fin 4) ≃ (Fin m → Fin 4) where
  toFun := swapView
  invFun := swapView
  left_inv := swapView_swapView
  right_inv := swapView_swapView

/- A sum over outcomes is a double sum over the two action profiles. -/
theorem sum_outcome {m : ℕ} {M : Type*} [AddCommMonoid M]
    (f : (Fin m → Bool) → (Fin m → Bool) → M) :
    ∑ ω : Fin m → Fin 4, f (own ω) (other ω) = ∑ a, ∑ a', f a a' := by
  rw [← Fintype.sum_prod_type']
  exact (outcomeEquiv m).sum_comp fun x => f x.1 x.2

/-- **Behaviour strategy in a multichannel game.** In a game of `m` channels, a strategy gives,
for every round `t`, every history `h = (ω₀, …, ω_{t-1})` of the outcomes of the earlier rounds
and every action profile `a : Fin m → Bool`, the probability `play t h a` of playing `a` in round
`t`: the values are nonnegative and sum to `1` over the profiles. Each outcome
`ωᵢ : Fin m → Fin 4` records the outcome of every game, `0 = CC`, `1 = CD`, `2 = DC`, `3 = DD`,
with the strategy's own action first, and `a k = true` means cooperation in game `k`.

Source: K. Donahue, O. P. Hauser, M. A. Nowak and C. Hilbe, Nature Communications 11 (2020), 3885,
Supplementary Note 2 and Supplementary Note 3 (strategies that may depend on the whole history).
Letting a player correlate its actions across the games is a generalization made here: in the
source, players decide independently for each game. -/
@[ext]
structure Strategy (m : ℕ) where
  /-- The probability of playing the action profile `a` in round `t` after the history `h`. -/
  play : (t : ℕ) → (Fin t → Fin m → Fin 4) → (Fin m → Bool) → ℝ
  /-- Every probability is nonnegative. -/
  play_nonneg : ∀ t h a, 0 ≤ play t h a
  /-- The probabilities of the profiles sum to `1`. -/
  sum_play : ∀ t h, ∑ a, play t h a = 1

variable {m : ℕ}

/- The history seen from the co-player's side. -/
def swapHist {t : ℕ} (h : Fin t → Fin m → Fin 4) : Fin t → Fin m → Fin 4 := fun i => swapView (h i)

/- The weight of outcome `ω` in round `t` after the history `h`, read from player I's side, when
player I uses `σ` and player II uses `τ`: the players act independently, and player II reads the
history with `CD` and `DC` exchanged in every game. -/
def stepProb (σ τ : Strategy m) (t : ℕ) (h : Fin t → Fin m → Fin 4) (ω : Fin m → Fin 4) : ℝ :=
  σ.play t h (own ω) * τ.play t (swapHist h) (other ω)

/- The weight of the history `h` of the first `t` rounds: the product of the weights of its
outcomes. -/
def histProb (σ τ : Strategy m) : (t : ℕ) → (Fin t → Fin m → Fin 4) → ℝ
  | 0, _ => 1
  | t + 1, h => histProb σ τ t (Fin.init h) * stepProb σ τ t (Fin.init h) (h (Fin.last t))

/-- **Round outcome distribution of a multichannel game.** When player I uses `σ` and player II
uses `τ`, `outcomeDist σ τ t ω` is the sum, over the histories `h` of the first `t` rounds, of the
weight of `h` times the weight of the outcome `ω : Fin m → Fin 4` in round `t` after `h`. In each
round both players act independently: player I plays the profile `a` with probability
`σ.play t h a` and player II the profile `a'` with probability `τ.play t h' a'`, where `h'` is `h`
with `CD` and `DC` exchanged in every game; the weight of a history is the product of the weights
of its outcomes. Outcomes are seen from player I's side.

Source: K. Donahue, O. P. Hauser, M. A. Nowak and C. Hilbe, Nature Communications 11 (2020), 3885,
Supplementary Note 5, proof of Akin's lemma, Eq. (51), where `v(t)` is the expected outcome
distribution of round `t`. -/
def outcomeDist (σ τ : Strategy m) (t : ℕ) (ω : Fin m → Fin 4) : ℝ :=
  ∑ h : Fin t → Fin m → Fin 4, histProb σ τ t h * stepProb σ τ t h ω

section Play

variable (σ τ : Strategy m)

/- A sum over the histories of `t + 1` rounds is a sum over the histories of `t` rounds and the
outcome of the last round. -/
private theorem sum_snoc {M : Type*} [AddCommMonoid M] (t : ℕ)
    (f : (Fin (t + 1) → Fin m → Fin 4) → M) :
    ∑ h, f h = ∑ h : Fin t → Fin m → Fin 4, ∑ ω, f (Fin.snoc h ω) := by
  rw [← (Fin.snocEquiv fun _ => Fin m → Fin 4).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  rfl

theorem stepProb_nonneg (t : ℕ) (h : Fin t → Fin m → Fin 4) (ω : Fin m → Fin 4) :
    0 ≤ stepProb σ τ t h ω :=
  mul_nonneg (σ.play_nonneg _ _ _) (τ.play_nonneg _ _ _)

theorem sum_stepProb (t : ℕ) (h : Fin t → Fin m → Fin 4) : ∑ ω, stepProb σ τ t h ω = 1 := by
  simp only [stepProb]
  rw [sum_outcome (fun a a' => σ.play t h a * τ.play t (swapHist h) a')]
  simp [← Finset.mul_sum, τ.sum_play, σ.sum_play]

theorem histProb_zero (h : Fin 0 → Fin m → Fin 4) : histProb σ τ 0 h = 1 := rfl

theorem histProb_snoc (t : ℕ) (h : Fin t → Fin m → Fin 4) (ω : Fin m → Fin 4) :
    histProb σ τ (t + 1) (Fin.snoc h ω) = histProb σ τ t h * stepProb σ τ t h ω := by
  simp [histProb]

theorem histProb_nonneg : ∀ (t : ℕ) (h : Fin t → Fin m → Fin 4), 0 ≤ histProb σ τ t h
  | 0, _ => zero_le_one
  | t + 1, _ => mul_nonneg (histProb_nonneg t _) (stepProb_nonneg σ τ t _ _)

theorem sum_histProb : ∀ t : ℕ, ∑ h : Fin t → Fin m → Fin 4, histProb σ τ t h = 1
  | 0 => by simp [histProb_zero]
  | t + 1 => by
    rw [sum_snoc]
    simp only [histProb_snoc, ← Finset.mul_sum, sum_stepProb, mul_one]
    exact sum_histProb t

theorem outcomeDist_nonneg (t : ℕ) (ω : Fin m → Fin 4) : 0 ≤ outcomeDist σ τ t ω :=
  Finset.sum_nonneg fun h _ => mul_nonneg (histProb_nonneg σ τ t h) (stepProb_nonneg σ τ t h ω)

theorem sum_outcomeDist (t : ℕ) : ∑ ω, outcomeDist σ τ t ω = 1 := by
  unfold outcomeDist
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, sum_stepProb, mul_one]
  exact sum_histProb σ τ t

/- Round `t + 1` is reached through a history of `t` rounds followed by one more outcome. -/
theorem outcomeDist_succ (t : ℕ) (ω : Fin m → Fin 4) :
    outcomeDist σ τ (t + 1) ω = ∑ h : Fin t → Fin m → Fin 4, ∑ a, histProb σ τ t h *
      stepProb σ τ t h a * stepProb σ τ (t + 1) (Fin.snoc h a) ω := by
  unfold outcomeDist
  rw [sum_snoc]
  simp only [histProb_snoc]

/- A weighted sum over the outcomes of round `t` that depends only on player I's profile is the
mean, over the histories, of that weight under player I's mixed action. -/
theorem sum_outcomeDist_own (t : ℕ) (f : (Fin m → Bool) → ℝ) :
    ∑ ω, outcomeDist σ τ t ω * f (own ω) =
      ∑ h : Fin t → Fin m → Fin 4, histProb σ τ t h * ∑ a, σ.play t h a * f a := by
  simp only [outcomeDist, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ => ?_
  calc ∑ ω, histProb σ τ t h * stepProb σ τ t h ω * f (own ω)
      = ∑ a, ∑ a', histProb σ τ t h * (σ.play t h a * τ.play t (swapHist h) a') * f a :=
        sum_outcome (fun (a a' : Fin m → Bool) =>
          histProb σ τ t h * (σ.play t h a * τ.play t (swapHist h) a') * f a)
    _ = histProb σ τ t h * ∑ a, σ.play t h a * f a := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        have e : ∀ a', histProb σ τ t h * (σ.play t h a * τ.play t (swapHist h) a') * f a =
            histProb σ τ t h * (σ.play t h a * f a) * τ.play t (swapHist h) a' := fun a' => by
          ring
        simp only [e, ← Finset.mul_sum, τ.sum_play, mul_one]

/- The same for player II's profile, read through the swapped history. -/
theorem sum_outcomeDist_other (t : ℕ) (f : (Fin m → Bool) → ℝ) :
    ∑ ω, outcomeDist σ τ t ω * f (other ω) =
      ∑ h : Fin t → Fin m → Fin 4, histProb σ τ t h * ∑ a, τ.play t (swapHist h) a * f a := by
  simp only [outcomeDist, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ => ?_
  calc ∑ ω, histProb σ τ t h * stepProb σ τ t h ω * f (other ω)
      = ∑ a, ∑ a', histProb σ τ t h * (σ.play t h a * τ.play t (swapHist h) a') * f a' :=
        sum_outcome (fun (a a' : Fin m → Bool) =>
          histProb σ τ t h * (σ.play t h a * τ.play t (swapHist h) a') * f a')
    _ = histProb σ τ t h * ∑ a, τ.play t (swapHist h) a * f a := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        have e : ∀ x, histProb σ τ t h * (σ.play t h x * τ.play t (swapHist h) a) * f a =
            histProb σ τ t h * (τ.play t (swapHist h) a * f a) * σ.play t h x := fun x => by
          ring
        simp only [e, ← Finset.mul_sum, σ.sum_play, mul_one]

end Play

/-! ### Exchanging the players -/

section Swap

variable (σ τ : Strategy m)

theorem stepProb_swap (t : ℕ) (h : Fin t → Fin m → Fin 4) (ω : Fin m → Fin 4) :
    stepProb τ σ t h ω = stepProb σ τ t (swapHist h) (swapView ω) := by
  have hh : swapHist (swapHist h) = h := by
    funext i
    exact swapView_swapView (h i)
  simp only [stepProb, own_swapView, other_swapView, hh]
  ring

theorem histProb_swap : ∀ (t : ℕ) (h : Fin t → Fin m → Fin 4),
    histProb τ σ t h = histProb σ τ t (swapHist h)
  | 0, _ => rfl
  | t + 1, h => by
    rw [histProb, histProb, histProb_swap t, stepProb_swap]
    rfl

theorem outcomeDist_swap (t : ℕ) (ω : Fin m → Fin 4) :
    outcomeDist τ σ t ω = outcomeDist σ τ t (swapView ω) := by
  unfold outcomeDist
  exact Fintype.sum_equiv ((Equiv.refl (Fin t)).arrowCongr (swapEquiv m)) _ _ fun h => by
    rw [histProb_swap, stepProb_swap]
    rfl

/- In self-play the outcome distribution is symmetric. -/
theorem outcomeDist_self_swap (t : ℕ) (ω : Fin m → Fin 4) :
    outcomeDist σ σ t (swapView ω) = outcomeDist σ σ t ω := by
  rw [← outcomeDist_swap]

/- In self-play, a weight of player II's profile has the same mean as that weight of player I's. -/
theorem sum_outcomeDist_self_other (t : ℕ) (f : (Fin m → Bool) → ℝ) :
    ∑ ω, outcomeDist σ σ t ω * f (other ω) = ∑ ω, outcomeDist σ σ t ω * f (own ω) := by
  refine Fintype.sum_equiv (swapEquiv m) _ _ fun ω => ?_
  simp only [swapEquiv, Equiv.coe_fn_mk, outcomeDist_self_swap, own_swapView]

end Swap

/-! ### Products over the games -/

/- A sum over action profiles of a product of per-game weights is the product of the per-game
sums (`Fintype.prod_sum` with `Fintype.sum_bool`). -/
private theorem sum_prod_bool (w : Fin m → Bool → ℝ) :
    ∑ a : Fin m → Bool, ∏ k, w k (a k) = ∏ k, (w k true + w k false) := by
  rw [← Fintype.prod_sum]
  simp

/- The probability of action `x` for a cooperation probability `q`. -/
def bern (q : ℝ) (x : Bool) : ℝ := if x then q else 1 - q

theorem bern_nonneg {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) (x : Bool) : 0 ≤ bern q x := by
  cases x <;> simp [bern, hq.1, hq.2]

/- The probability of the profile `a` when the player cooperates in game `k` with probability
`q k`, independently across the games. -/
def productProb (q : Fin m → ℝ) (a : Fin m → Bool) : ℝ := ∏ k, bern (q k) (a k)

theorem productProb_nonneg {q : Fin m → ℝ} (hq : ∀ k, q k ∈ Set.Icc (0 : ℝ) 1)
    (a : Fin m → Bool) : 0 ≤ productProb q a :=
  Finset.prod_nonneg fun k _ => bern_nonneg (hq k) (a k)

theorem sum_productProb (q : Fin m → ℝ) : ∑ a, productProb q a = 1 := by
  unfold productProb
  rw [sum_prod_bool (fun k x => bern (q k) x)]
  simp [bern]

/- Under independent play, the player cooperates in game `k` with probability `q k`. -/
theorem sum_productProb_mul_ite (q : Fin m → ℝ) (k : Fin m) :
    ∑ a, productProb q a * (if a k then 1 else 0) = q k := by
  have e : ∀ a : Fin m → Bool, productProb q a * (if a k then 1 else 0) =
      ∏ j, (bern (q j) (a j) * if j = k then (if a j then 1 else 0) else 1) := by
    intro a
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ k]
    simp [productProb]
  rw [Finset.sum_congr rfl fun a _ => e a,
    sum_prod_bool (fun j x => bern (q j) x * if j = k then (if x then 1 else 0) else 1),
    Finset.prod_eq_single k]
  · simp [bern]
  · intro j _ hj
    simp [bern, hj]
  · simp

/- Under independent play, the player cooperates in every game with probability `∏ k, q k`. -/
theorem productProb_true (q : Fin m → ℝ) : productProb q (fun _ => true) = ∏ k, q k := by
  simp [productProb, bern]

/-! ### Implementation errors -/

/- The probability that an intended action `x` is implemented as `y`, for the error rate `ε`. -/
def flipProb (ε : ℝ) (x y : Bool) : ℝ := if x = y then 1 - ε else ε

theorem flipProb_nonneg {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) 1) (x y : Bool) :
    0 ≤ flipProb ε x y := by
  unfold flipProb
  split_ifs <;> linarith [hε.1, hε.2]

theorem flipProb_true_add_false (ε : ℝ) (x : Bool) :
    flipProb ε x true + flipProb ε x false = 1 := by
  cases x <;> simp [flipProb]

/-- **Strategy with implementation errors in a multichannel game.** For an error rate
`ε ∈ [0, 1]`, `withErrors ε σ` plays the action profile `a'` in round `t` after the history `h`
with probability `∑ a, σ.play t h a * ∏ k, e (a k) (a' k)`, where `e x y = 1 - ε` if `x = y` and
`e x y = ε` otherwise: the player intends the profile `a` that `σ` prescribes, and each intended
action, in each game, is implemented as the opposite action independently with probability `ε`.
The history the strategy reads consists of the implemented actions.

Source: K. Donahue, O. P. Hauser, M. A. Nowak and C. Hilbe, Nature Communications 11 (2020), 3885,
Methods, "Multichannel games", and Supplementary Note 2 (errors with a uniform probability `ε`). -/
def withErrors (ε : Set.Icc (0 : ℝ) 1) (σ : Strategy m) : Strategy m where
  play t h a' := ∑ a, σ.play t h a * ∏ k, flipProb ε (a k) (a' k)
  play_nonneg t h a' := Finset.sum_nonneg fun a _ => mul_nonneg (σ.play_nonneg t h a)
    (Finset.prod_nonneg fun k _ => flipProb_nonneg ε.2 _ _)
  sum_play t h := by
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum]
    have hf : ∀ a : Fin m → Bool, ∑ a' : Fin m → Bool, ∏ k, flipProb ε (a k) (a' k) = 1 :=
      fun a => by
        rw [sum_prod_bool (fun k y => flipProb ε (a k) y)]
        simp [flipProb_true_add_false]
    simp only [hf, mul_one, σ.sum_play]

/- An intended cooperation probability `q` becomes `(1 - ε) q + ε (1 - q)` under errors. -/
def perturb (ε q : ℝ) : ℝ := (1 - ε) * q + ε * (1 - q)

theorem perturb_mem {ε q : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    perturb ε q ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨hε₀, hε₁⟩ := hε
  obtain ⟨hq₀, hq₁⟩ := hq
  constructor <;> unfold perturb <;> nlinarith [mul_nonneg hε₀ hq₀, mul_nonneg (sub_nonneg.2 hε₁)
    (sub_nonneg.2 hq₁)]

/- Independent intended play with errors is independent play with perturbed probabilities. -/
theorem sum_productProb_mul_flip (ε : ℝ) (q : Fin m → ℝ) (a' : Fin m → Bool) :
    ∑ a, productProb q a * ∏ k, flipProb ε (a k) (a' k) =
      productProb (fun k => perturb ε (q k)) a' := by
  simp only [productProb, ← Finset.prod_mul_distrib]
  rw [sum_prod_bool (fun k x => bern (q k) x * flipProb ε x (a' k))]
  refine Finset.prod_congr rfl fun k _ => ?_
  cases a' k <;> simp [bern, flipProb, perturb] <;> ring

/-! ### Reactive strategies -/

/- The cooperation probabilities of a reactive strategy in round `t` after the history `h`: the
first move `p₀` in round `0`, and `p k a'` in game `k` afterwards, where `a'` is the co-player's
profile in the previous round. -/
def reactiveCoop (p : Fin m → (Fin m → Bool) → ℝ) (p₀ : Fin m → ℝ) :
    (t : ℕ) → (Fin t → Fin m → Fin 4) → Fin m → ℝ
  | 0, _ => p₀
  | t + 1, h => fun k => p k (other (h (Fin.last t)))

theorem reactiveCoop_mem {p : Fin m → (Fin m → Bool) → ℝ} {p₀ : Fin m → ℝ}
    (hp : ∀ k a, p k a ∈ Set.Icc (0 : ℝ) 1) (hp₀ : ∀ k, p₀ k ∈ Set.Icc (0 : ℝ) 1) :
    ∀ (t : ℕ) (h : Fin t → Fin m → Fin 4) (k : Fin m), reactiveCoop p p₀ t h k ∈ Set.Icc (0 : ℝ) 1
  | 0, _, k => hp₀ k
  | _ + 1, _, k => hp k _

/-- **Reactive strategy in a multichannel game.** For cooperation probabilities
`p k a ∈ [0, 1]`, one for each game `k` and each action profile `a : Fin m → Bool` of the
co-player, and a first move `p₀ k ∈ [0, 1]`, `reactive p p₀` cooperates in round `0` in game `k`
with probability `p₀ k`, and in round `t + 1` with probability `p k a`, where `a` is the co-player's
profile in round `t`; it decides independently in each game, so it plays the profile `x` with
probability `∏ k, (q k if x k, 1 - q k otherwise)` for these probabilities `q k`. The family `p` is
an element of the set `𝓡_L` of linked reactive strategies; one with `p k a` depending only on `a k`
is an unlinked reactive strategy.

Source: K. Donahue, O. P. Hauser, M. A. Nowak and C. Hilbe, Nature Communications 11 (2020), 3885,
Methods, "Multichannel games", Eqs. (6)–(7), and Supplementary Note 2, Eqs. (4)–(6) and (10)–(11),
where the first move is left unspecified. -/
def reactive (p : Fin m → (Fin m → Bool) → ℝ) (p₀ : Fin m → ℝ)
    (hp : ∀ k a, p k a ∈ Set.Icc (0 : ℝ) 1) (hp₀ : ∀ k, p₀ k ∈ Set.Icc (0 : ℝ) 1) : Strategy m where
  play t h a := productProb (reactiveCoop p p₀ t h) a
  play_nonneg t h a := productProb_nonneg (reactiveCoop_mem hp hp₀ t h) a
  sum_play _ _ := sum_productProb _

section Reactive

variable {p : Fin m → (Fin m → Bool) → ℝ} {p₀ : Fin m → ℝ}
  (hp : ∀ k a, p k a ∈ Set.Icc (0 : ℝ) 1) (hp₀ : ∀ k, p₀ k ∈ Set.Icc (0 : ℝ) 1)

theorem reactive_play (t : ℕ) (h : Fin t → Fin m → Fin 4) (a : Fin m → Bool) :
    (reactive p p₀ hp hp₀).play t h a = productProb (reactiveCoop p p₀ t h) a := rfl

/- A reactive strategy with errors is the reactive strategy of the perturbed probabilities. -/
theorem withErrors_reactive (ε : Set.Icc (0 : ℝ) 1) :
    withErrors ε (reactive p p₀ hp hp₀) =
      reactive (fun k a => perturb ε (p k a)) (fun k => perturb ε (p₀ k))
        (fun k a => perturb_mem ε.2 (hp k a)) (fun k => perturb_mem ε.2 (hp₀ k)) := by
  apply Strategy.ext
  funext t h a'
  change ∑ a, productProb (reactiveCoop p p₀ t h) a * ∏ k, flipProb ε (a k) (a' k) = _
  rw [sum_productProb_mul_flip]
  cases t <;> rfl

/- Player I's probability of cooperating in game `k` in round `t`. -/
def coopOne (σ τ : Strategy m) (t : ℕ) (k : Fin m) : ℝ :=
  ∑ ω, outcomeDist σ τ t ω * (if own ω k then 1 else 0)

/- Player II's probability of cooperating in game `k` in round `t`. -/
def coopTwo (σ τ : Strategy m) (t : ℕ) (k : Fin m) : ℝ :=
  ∑ ω, outcomeDist σ τ t ω * (if other ω k then 1 else 0)

/- Exchanging the players exchanges their cooperation rates. -/
theorem coopOne_swap (σ τ : Strategy m) (t : ℕ) (k : Fin m) :
    coopOne τ σ t k = coopTwo σ τ t k := by
  unfold coopOne coopTwo
  refine Fintype.sum_equiv (swapEquiv m) _ _ fun ω => ?_
  simp only [swapEquiv, Equiv.coe_fn_mk, outcomeDist_swap σ τ, other_swapView]

/- **Akin's identity.** Against any co-player, a reactive strategy cooperates in game `k` in round
`t + 1` with the mean of `p k a` over the co-player's profile `a` in round `t`. -/
theorem coopOne_reactive_succ (τ : Strategy m) (t : ℕ) (k : Fin m) :
    coopOne (reactive p p₀ hp hp₀) τ (t + 1) k =
      ∑ ω, outcomeDist (reactive p p₀ hp hp₀) τ t ω * p k (other ω) := by
  refine (sum_outcomeDist_own (reactive p p₀ hp hp₀) τ (t + 1) fun a => if a k then 1 else 0).trans
    ?_
  simp only [reactive_play, sum_productProb_mul_ite]
  rw [sum_snoc]
  simp only [histProb_snoc, outcomeDist, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun ω _ => ?_
  simp [reactiveCoop]

/- Two reactive strategies reach mutual cooperation in every game in round `t + 1` with the mean,
over the outcome `ω` of round `t`, of `∏ k, p k (other ω)` times `∏ k, q k (own ω)`. -/
theorem outcomeDist_reactive_allC_succ {q : Fin m → (Fin m → Bool) → ℝ} {q₀ : Fin m → ℝ}
    (hq : ∀ k a, q k a ∈ Set.Icc (0 : ℝ) 1) (hq₀ : ∀ k, q₀ k ∈ Set.Icc (0 : ℝ) 1) (t : ℕ) :
    outcomeDist (reactive p p₀ hp hp₀) (reactive q q₀ hq hq₀) (t + 1) (fun _ => 0) =
      ∑ ω, outcomeDist (reactive p p₀ hp hp₀) (reactive q q₀ hq hq₀) t ω *
        ((∏ k, p k (other ω)) * ∏ k, q k (own ω)) := by
  rw [outcomeDist_succ]
  simp only [outcomeDist, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => Finset.sum_congr rfl fun h _ => ?_
  have e1 : own (fun _ : Fin m => (0 : Fin 4)) = fun _ => true := rfl
  have e2 : other (fun _ : Fin m => (0 : Fin 4)) = fun _ => true := rfl
  have e3 : swapHist (Fin.snoc h ω : Fin (t + 1) → Fin m → Fin 4) (Fin.last t) = swapView ω := by
    simp [swapHist]
  simp only [stepProb, e1, e2, reactive_play, productProb_true, reactiveCoop, Fin.snoc_last, e3,
    other_swapView]

/- A co-player whose mixed action never changes plays its profiles with those probabilities in
every round. -/
theorem sum_outcomeDist_other_of_const (σ τ : Strategy m) {f : (Fin m → Bool) → ℝ}
    (hf : ∀ t h, τ.play t h = f) (t : ℕ) (g : (Fin m → Bool) → ℝ) :
    ∑ ω, outcomeDist σ τ t ω * g (other ω) = ∑ a, f a * g a := by
  rw [sum_outcomeDist_other]
  simp only [hf, ← Finset.sum_mul, sum_histProb, one_mul]

end Reactive

/-! ### One channel -/

/- A strategy of the iterated prisoner's dilemma as a strategy of the one-channel game. -/
def ofSingle (σ : IteratedGameMeanDistribution.Strategy) : Strategy 1 where
  play t h a := bern (σ.coop t fun i => h i 0) (a 0)
  play_nonneg t h a := bern_nonneg (σ.coop_mem t _) (a 0)
  sum_play t h := by
    rw [← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp]
    simp [bern]

/- For one channel, `ofSingle` strategies give the step weights of the iterated prisoner's dilemma,
for every round and history. -/
private theorem stepProb_ofSingle (σ τ : IteratedGameMeanDistribution.Strategy) (t : ℕ)
    (h : Fin t → Fin 1 → Fin 4) (ω : Fin 1 → Fin 4) :
    stepProb (ofSingle σ) (ofSingle τ) t h ω =
      IteratedGameMeanDistribution.stepProb σ τ t (fun i => h i 0) (ω 0) := by
  simp only [stepProb, ofSingle, IteratedGameMeanDistribution.stepProb, own, other]
  have hs : (fun i => swapHist h i 0) = Equiv.swap 1 2 ∘ fun i => h i 0 := rfl
  rw [hs]
  generalize ω 0 = o
  fin_cases o <;> simp [bern, actions]

/- For one channel, `ofSingle` strategies give the history weights of the iterated prisoner's
dilemma, for every round and history. -/
private theorem histProb_ofSingle (σ τ : IteratedGameMeanDistribution.Strategy) :
    ∀ (t : ℕ) (h : Fin t → Fin 1 → Fin 4), histProb (ofSingle σ) (ofSingle τ) t h =
      IteratedGameMeanDistribution.histProb σ τ t (fun i => h i 0)
  | 0, _ => rfl
  | t + 1, h => by
    rw [histProb, IteratedGameMeanDistribution.histProb, histProb_ofSingle σ τ t,
      stepProb_ofSingle]
    rfl

/- For one channel, the round distributions are those of the iterated prisoner's dilemma. -/
theorem outcomeDist_ofSingle (σ τ : IteratedGameMeanDistribution.Strategy) (t : ℕ)
    (ω : Fin 1 → Fin 4) :
    outcomeDist (ofSingle σ) (ofSingle τ) t ω =
      IteratedGameMeanDistribution.outcomeDist σ τ t (ω 0) := by
  unfold outcomeDist IteratedGameMeanDistribution.outcomeDist
  refine Fintype.sum_equiv ((Equiv.refl (Fin t)).arrowCongr (Equiv.funUnique (Fin 1) (Fin 4))) _ _
    fun h => ?_
  rw [histProb_ofSingle, stepProb_ofSingle]
  rfl

end Domains.Biology.Ecology.MultichannelGameDistribution
