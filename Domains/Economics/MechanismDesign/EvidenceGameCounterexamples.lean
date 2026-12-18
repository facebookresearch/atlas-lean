/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Economics.MechanismDesign.EvidenceGames
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Evidence games whose equilibria differ from the optimal mechanism

Two evidence games, with quadratic payoffs `h t x = -(x - v t)²` for the principal and a uniform
prior, in which an equilibrium of the game without commitment has an outcome other than the optimal
mechanism outcome, because the equilibrium fails one of the conditions (A0) and (P0) of
truth-leaning, and the optimal mechanism outcome of a third such game.

## Main results

* `outcome_ne_of_not_satisfiesA0`: three types with values `0`, `2`, `4` and messages
  `L(0) = {0}`, `L(2) = {0, 2, 4}`, `L(4) = {0, 4}`. The unique optimal mechanism outcome is
  `(0, 3, 3)`, the unique equilibrium satisfying (A0) and (P0) has types `2` and `4` send `4` and
  the reward scheme `(0, 2, 3)`, and another equilibrium, which satisfies (P0) but not (A0), has
  the strictly worse outcome `(2, 2, 2)`.
* `outcome_ne_of_conditionalValue`: four types with values `0`, `3`, `10`, `11` and messages
  `L(0) = T`, `L(3) = {3}`, `L(10) = {3, 10}`, `L(11) = {3, 11}`. The unique equilibrium
  satisfying (A0) and (P0) has type `0` send `10` and `11` with probabilities `3/7` and `4/7`,
  every other type reveal itself, and the reward scheme `(0, 3, 7, 7)`, with outcome `(7, 3, 7, 7)`,
  the unique optimal mechanism outcome. The uninformative equilibrium with the reward scheme
  `(0, 6, 5, 11/2)` satisfies (A0), rewards each unused message with the value of the prior
  conditioned on the types that can send it, and has outcome `(6, 6, 6, 6)`.
* `isOptimalMechanismOutcome_iff_twoPieces`: four types with values `0`, `2`, `4`, `6` and
  messages `L(0) = {0, 4}`, `L(2) = T`, `L(4) = {4}`, `L(6) = {4, 6}`. The unique optimal mechanism
  outcome is `(2, 4, 2, 4)`.

## Implementation notes

* The games are any evidence games with the stated prior, messages and payoffs, so every
  assumption of evidence games holds. Types are indexed by `Fin 3` and `Fin 4` in increasing order
  of value, and reward schemes, strategies and outcomes list the types in that order.
* With quadratic payoffs every average payoff is single-peaked (`isSinglePeaked_sum_quad`) and the
  value of a probability vector is its mean value (`value_eq_sum`, `typeValue_eq`, `setValue_eq`),
  so condition (P) at a message sent with positive probability says that its reward times its
  weight is the prior-weighted sum of the values of the types that send it (`mul_messageProb_eq`,
  `eq_value_of_mul_messageProb_eq`).
* Public helpers, with comments: `EvidenceGame.isSinglePeaked_sum_quad`,
  `EvidenceGame.value_eq_sum`, `EvidenceGame.typeValue_eq`, `EvidenceGame.setValue_eq`,
  `EvidenceGame.mul_messageProb_eq`, `EvidenceGame.eq_value_of_mul_messageProb_eq`,
  `EvidenceGame.le_of_isEquilibrium` and `EvidenceGame.eq_outcome_of_forall_le`.

## References

* S. Hart, I. Kremer and M. Perry, "Evidence games: truth and commitment", *American Economic
  Review* 107(3) (2017), 690–713, Appendix B.4 (Example 6, pp. 709–710), B.5 (Example 7, p. 710)
  and B.6 (Example 8, pp. 710–711); the published version, on Hart's site,
  https://math.huji.ac.il/~hart/papers/st-ne-aer.pdf.
-/

@[expose] public section

namespace Domains.Economics.MechanismDesign.EvidenceGames

open Finset MathlibExt.Analysis.Calculus.SinglePeaked MathlibExt.Probability.FiniteDist
  MathlibExt.Probability.Statistics.Bayesian

namespace EvidenceGame

section Quadratic

variable {T : Type*} [Fintype T]

-- Under weights summing to `1`, the average quadratic loss is a downward parabola with vertex at
-- the average value.
private theorem sum_quad_eq (v q : T → ℝ) (hq : ∑ t, q t = 1) (x : ℝ) :
    ∑ t, q t * -(x - v t) ^ 2 =
      -(x - ∑ t, q t * v t) ^ 2 + ((∑ t, q t * v t) ^ 2 - ∑ t, q t * v t ^ 2) := by
  have h : ∀ t, q t * -(x - v t) ^ 2 = -(x ^ 2) * q t + 2 * x * (q t * v t) - q t * v t ^ 2 :=
    fun t => by ring
  simp_rw [h, sum_sub_distrib, sum_add_distrib, ← mul_sum, hq]
  ring

private theorem hasDerivAt_quad (v q : T → ℝ) (hq : ∑ t, q t = 1) (x : ℝ) :
    HasDerivAt (fun y => ∑ t, q t * -(y - v t) ^ 2) (-(2 * (x - ∑ t, q t * v t))) x := by
  set m := ∑ t, q t * v t
  set c := m ^ 2 - ∑ t, q t * v t ^ 2
  have hf : (fun y => ∑ t, q t * -(y - v t) ^ 2) = fun y => -(y - m) ^ 2 + c :=
    funext (sum_quad_eq v q hq)
  rw [hf]
  have h := (((hasDerivAt_id x).sub_const m).pow 2).neg.add_const c
  convert h using 1 <;> simp

-- Under weights summing to `1`, the average quadratic loss is single-peaked.
theorem isSinglePeaked_sum_quad (v q : T → ℝ) (hq : ∑ t, q t = 1) :
    IsSinglePeaked fun x => ∑ t, q t * -(x - v t) ^ 2 := by
  refine ⟨fun x => (hasDerivAt_quad v q hq x).differentiableAt, ∑ t, q t * v t, ?_, ?_, ?_⟩
  · rw [(hasDerivAt_quad v q hq _).deriv]
    ring
  · intro x hx
    rw [(hasDerivAt_quad v q hq x).deriv]
    linarith
  · intro x hx
    rw [(hasDerivAt_quad v q hq x).deriv]
    linarith

-- With quadratic payoffs, the value of weights summing to `1` is their average value.
theorem value_eq_sum (G : EvidenceGame T) {v : T → ℝ} (hh : ∀ t x, G.payoff t x = -(x - v t) ^ 2)
    {q : T → ℝ} (hq : ∑ t, q t = 1) : G.value q = ∑ t, q t * v t := by
  have hmix : G.mixPayoff q = fun x => ∑ t, q t * -(x - v t) ^ 2 := by
    funext x
    simp only [mixPayoff, hh]
  rw [value, hmix]
  exact peak_eq_of_deriv_eq_zero (isSinglePeaked_sum_quad v q hq) (by
    rw [(hasDerivAt_quad v q hq _).deriv]
    ring)

-- With quadratic payoffs, the value of a type is its value.
theorem typeValue_eq [DecidableEq T] (G : EvidenceGame T) {v : T → ℝ}
    (hh : ∀ t x, G.payoff t x = -(x - v t) ^ 2) (t : T) : G.typeValue t = v t := by
  rw [typeValue, G.value_eq_sum hh (by simp)]
  simp [Pi.single_apply]

-- With quadratic payoffs, condition (P) at a message sent with positive probability: its reward
-- times its weight is the prior-weighted sum of the values of the types that send it.
theorem mul_messageProb_eq (G : EvidenceGame T) {v : T → ℝ}
    (hh : ∀ t x, G.payoff t x = -(x - v t) ^ 2) {σ : T → T → ℝ} {ρ : T → ℝ} {s : T}
    (hP : ρ s = G.value (G.posterior σ s)) (hs : 0 < G.messageProb σ s) :
    ρ s * G.messageProb σ s = ∑ t, G.prior t * σ t s * v t := by
  rw [hP, G.value_eq_sum hh (G.sum_posterior σ hs), sum_mul]
  refine sum_congr rfl fun t _ => ?_
  simp only [posterior, finitePosterior]
  rw [show finiteEvidence G.prior (fun t => σ t s) = G.messageProb σ s from rfl]
  field_simp

-- With quadratic payoffs, the value of a nonempty set of types is the prior-weighted average of
-- their values.
theorem setValue_eq [DecidableEq T] (G : EvidenceGame T) {v : T → ℝ}
    (hh : ∀ t x, G.payoff t x = -(x - v t) ^ 2) {R : Finset T} (hR : R.Nonempty) :
    G.setValue R = (∑ t ∈ R, G.prior t * v t) / ∑ r ∈ R, G.prior r := by
  have hP : 0 < ∑ r ∈ R, G.prior r := sum_pos (fun r _ => G.prior_pos r) hR
  have hq : ∑ t, (if t ∈ R then G.prior t / ∑ r ∈ R, G.prior r else 0) = 1 := by
    rw [sum_ite_mem, univ_inter, ← sum_div, div_self hP.ne']
  rw [setValue, G.value_eq_sum hh hq]
  simp only [ite_mul, zero_mul]
  rw [sum_ite_mem, univ_inter, sum_div]
  exact sum_congr rfl fun t _ => by ring

end Quadratic

variable {T : Type*} [Fintype T] (G : EvidenceGame T)

-- Condition (A): a message that a type sends with positive probability has the largest reward
-- among its messages.
theorem le_of_isEquilibrium {σ : T → T → ℝ} {ρ : T → ℝ} (hE : G.IsEquilibrium σ ρ) {t s r : T}
    (hts : 0 < σ t s) (hr : r ∈ G.messages t) : ρ r ≤ ρ s := by
  rw [hE.2.1 t s hts]
  exact G.le_outcome ρ hr

-- An available message with the largest reward among a type's messages gives the outcome.
theorem eq_outcome_of_forall_le {ρ : T → ℝ} {t s : T} (hs : s ∈ G.messages t)
    (h : ∀ r ∈ G.messages t, ρ r ≤ ρ s) : ρ s = G.outcome ρ t :=
  le_antisymm (G.le_outcome ρ hs) (sup'_le _ _ h)

-- With quadratic payoffs, the converse of `mul_messageProb_eq`: a reward with that product is the
-- value of the posterior.
theorem eq_value_of_mul_messageProb_eq {v : T → ℝ} (hh : ∀ t x, G.payoff t x = -(x - v t) ^ 2)
    {σ : T → T → ℝ} {ρ : T → ℝ} {s : T} (hs : 0 < G.messageProb σ s)
    (h : ρ s * G.messageProb σ s = ∑ t, G.prior t * σ t s * v t) :
    ρ s = G.value (G.posterior σ s) := by
  rw [G.value_eq_sum hh (G.sum_posterior σ hs)]
  have hmp : finiteEvidence G.prior (fun t => σ t s) = G.messageProb σ s := rfl
  simp only [posterior, finitePosterior, hmp]
  have : ∑ t, G.prior t * σ t s / G.messageProb σ s * v t =
      (∑ t, G.prior t * σ t s * v t) / G.messageProb σ s := by
    rw [sum_div]
    exact sum_congr rfl fun t _ => by ring
  rw [this, eq_div_iff hs.ne', h]

end EvidenceGame

open EvidenceGame

section WithoutA0

variable (G : EvidenceGame (Fin 3)) (hp : ∀ t, G.prior t = 1 / 3)
  (hL : G.messages = ![{0}, {0, 1, 2}, {0, 2}])
  (hh : ∀ t x, G.payoff t x = -(x - ![0, 2, 4] t) ^ 2)

include hL in
-- (IC) for the three types: `π 0 ≤ π 1`, `π 2 ≤ π 1` and `π 0 ≤ π 2`.
private theorem exists_outcome_eq_iff_three (π : Fin 3 → ℝ) :
    (∃ ρ, G.outcome ρ = π) ↔ π 0 ≤ π 1 ∧ π 2 ≤ π 1 ∧ π 0 ≤ π 2 := by
  rw [G.exists_outcome_eq_iff, hL]
  constructor
  · intro h
    exact ⟨h 1 0 (by decide), h 1 2 (by decide), h 2 0 (by decide)⟩
  · rintro ⟨h1, h2, h3⟩ t s hs
    fin_cases t <;> fin_cases s <;> simp_all

include hp hh in
private theorem expectedPayoff_three (π : Fin 3 → ℝ) :
    G.expectedPayoff π = -(π 0 ^ 2 + (π 1 - 2) ^ 2 + (π 2 - 4) ^ 2) / 3 := by
  simp only [expectedPayoff, Fin.sum_univ_three, hp, hh]
  simp
  ring

include hp in
private theorem messageProb_three (σ : Fin 3 → Fin 3 → ℝ) (s : Fin 3) :
    G.messageProb σ s = (σ 0 s + σ 1 s + σ 2 s) / 3 := by
  simp only [messageProb, finiteEvidence, Fin.sum_univ_three, hp]
  ring

include hp hh in
private theorem mul_messageProb_three {σ : Fin 3 → Fin 3 → ℝ} {ρ : Fin 3 → ℝ} {s : Fin 3}
    (hP : ρ s = G.value (G.posterior σ s)) (hs : 0 < G.messageProb σ s) :
    ρ s * (σ 0 s + σ 1 s + σ 2 s) = 2 * σ 1 s + 4 * σ 2 s := by
  have h := G.mul_messageProb_eq hh hP hs
  rw [messageProb_three G hp] at h
  simp only [Fin.sum_univ_three, hp] at h
  simp at h
  linarith

include hp hh in
private theorem eq_value_three {σ : Fin 3 → Fin 3 → ℝ} {ρ : Fin 3 → ℝ} {s : Fin 3}
    (hs : 0 < G.messageProb σ s) (h : ρ s * (σ 0 s + σ 1 s + σ 2 s) = 2 * σ 1 s + 4 * σ 2 s) :
    ρ s = G.value (G.posterior σ s) := by
  refine G.eq_value_of_mul_messageProb_eq hh hs ?_
  rw [messageProb_three G hp]
  simp only [Fin.sum_univ_three, hp]
  simp
  linarith

include hp hL hh in
-- An equilibrium satisfying (A0) and (P0) has type `0` send `0`, types `2` and `4` send `4`, and
-- the reward scheme `(0, 2, 3)`.
private theorem eq_of_satisfiesA0_three {σ : Fin 3 → Fin 3 → ℝ} {ρ : Fin 3 → ℝ}
    (hE : G.IsEquilibrium σ ρ) (hA0 : G.SatisfiesA0 σ ρ) (hP0 : G.SatisfiesP0 σ ρ) :
    σ = ![![1, 0, 0], ![0, 0, 1], ![0, 0, 1]] ∧ ρ = ![0, 2, 3] := by
  have hσ := hE.1
  have hnn : ∀ t s, 0 ≤ σ t s := fun t s => (hσ t).1.1 s
  have hsum : ∀ t, σ t 0 + σ t 1 + σ t 2 = 1 := fun t => by
    have h := (hσ t).1.2
    rwa [Fin.sum_univ_three] at h
  have hz : ∀ t s, s ∉ G.messages t → σ t s = 0 := fun t s => (hσ t).2 s
  have h01 : σ 0 1 = 0 := hz 0 1 (by rw [hL]; decide)
  have h02 : σ 0 2 = 0 := hz 0 2 (by rw [hL]; decide)
  have h21 : σ 2 1 = 0 := hz 2 1 (by rw [hL]; decide)
  have h00 : σ 0 0 = 1 := by linarith [hsum 0]
  have hmp := messageProb_three G hp σ
  have hv : ∀ s, G.typeValue s = ![0, 2, 4] s := G.typeValue_eq hh
  have hA : ∀ {t s r : Fin 3}, 0 < σ t s → r ∈ G.messages t → ρ r ≤ ρ s :=
    fun hts hr => G.le_of_isEquilibrium hE hts hr
  have hP : ∀ {s : Fin 3}, 0 < G.messageProb σ s →
      ρ s * (σ 0 s + σ 1 s + σ 2 s) = 2 * σ 1 s + 4 * σ 2 s :=
    fun hs => mul_messageProb_three G hp hh (hE.2.2 _ hs) hs
  have hm : ∀ {t r : Fin 3},
      r ∈ G.messages t ↔ r ∈ (![{0}, {0, 1, 2}, {0, 2}] : Fin 3 → Finset (Fin 3)) t :=
    fun {t r} => by rw [hL]
  -- The unused message `2` would be rewarded `v 2 = 2`, and a used one is sent only by type `2`.
  have hρ1 : ρ 1 = 2 := by
    rcases (hnn 1 1).lt_or_eq with h | h
    · have h' := hP (s := 1) (by rw [hmp]; linarith [hnn 2 1])
      rw [h01, h21] at h'
      have : ρ 1 * σ 1 1 = 2 * σ 1 1 := by linarith
      exact mul_right_cancel₀ h.ne' this
    · rw [hP0 1 (by rw [hmp, h01, h21, ← h]; ring), hv]
      simp
  -- Message `0` is sent by type `0`.
  have hρ0 : ρ 0 * (1 + σ 1 0 + σ 2 0) = 2 * σ 1 0 + 4 * σ 2 0 := by
    have h := hP (s := 0) (by rw [hmp, h00]; linarith [hnn 1 0, hnn 2 0])
    rwa [h00] at h
  -- Type `4` sends `4` for sure.
  have h22 : σ 2 2 = 1 := by
    by_cases hle : ρ 0 ≤ ρ 2
    · refine hA0 2 (G.eq_outcome_of_forall_le (G.mem_messages_self 2) fun r hr => ?_)
      rw [hm] at hr
      fin_cases r <;> simp_all
    · push Not at hle
      exfalso
      have h22 : σ 2 2 = 0 := by
        rcases (hnn 2 2).lt_or_eq with h | h
        · exact absurd (hA h (hm.2 (by decide))) (not_le.2 hle)
        · exact h.symm
      have h12 : σ 1 2 = 0 := by
        rcases (hnn 1 2).lt_or_eq with h | h
        · exact absurd (hA h (hm.2 (by decide))) (not_le.2 hle)
        · exact h.symm
      have h20 : σ 2 0 = 1 := by linarith [hsum 2]
      have hρ2 : ρ 2 = 4 := by
        rw [hP0 2 (by rw [hmp, h02, h12, h22]; ring), hv]
        simp
      rw [h20] at hρ0
      have ha := hnn 1 0
      have : ρ 0 = 2 := by
        have hpos : (0 : ℝ) < 2 + σ 1 0 := by linarith
        have h' : ρ 0 * (2 + σ 1 0) = 2 * (2 + σ 1 0) := by linarith
        exact mul_right_cancel₀ hpos.ne' h'
      linarith
  have h20 : σ 2 0 = 0 := by linarith [hsum 2]
  -- Message `4` is sent by type `4`, so its reward exceeds `2`.
  have hρ2 : ρ 2 * (σ 1 2 + 1) = 2 * σ 1 2 + 4 := by
    have h := hP (s := 2) (by rw [hmp, h02, h22]; linarith [hnn 1 2])
    rw [h02, h22] at h
    linarith
  have hρ2gt : 2 < ρ 2 := by
    have hc := hnn 1 2
    by_contra hcon
    push Not at hcon
    nlinarith
  -- Type `2` sends neither `2` nor `0`.
  have h11 : σ 1 1 = 0 := by
    rcases (hnn 1 1).lt_or_eq with h | h
    · have := hA h (hm.2 (by decide) : (2 : Fin 3) ∈ G.messages 1)
      linarith
    · exact h.symm
  have h10 : σ 1 0 = 0 := by
    rcases (hnn 1 0).lt_or_eq with h | h
    · have h' := hA h (hm.2 (by decide) : (1 : Fin 3) ∈ G.messages 1)
      rw [h20] at hρ0
      nlinarith
    · exact h.symm
  have h12 : σ 1 2 = 1 := by linarith [hsum 1]
  rw [h10, h20] at hρ0
  rw [h12] at hρ2
  refine ⟨?_, ?_⟩
  · funext t s
    fin_cases t <;> fin_cases s <;> simp [h00, h01, h02, h10, h11, h12, h20, h21, h22]
  · funext s
    fin_cases s <;> simp <;> linarith

include hp hL hh in
/-- **An equilibrium without (A0) whose outcome is worse than the optimal mechanism outcome.**
Consider an evidence game with three equally likely types, with values $0$, $2$ and $4$, in which
the principal's payoff from rewarding the type of value $t$ with $x$ is $-(x - t)^2$, and the
messages available to the types of values $0$, $2$ and $4$ are $L(0) = \{0\}$, $L(2) = \{0, 2, 4\}$
and $L(4) = \{0, 4\}$, a message being named by the value of its type. Reward schemes, strategies
and outcomes list the types in increasing order of value, and an outcome $\pi$ gives the principal
the expected payoff $H(\pi) = -\tfrac13 \sum_t (\pi_t - t)^2$. Condition (A0) asks that a type for
which its own message is a best available message send it for sure, and (P0) that a message that no
type sends be rewarded with the value of its type, the reward that maximizes the principal's payoff
from that type. Then:

1. the unique optimal mechanism outcome is $(0, 3, 3)$;
2. an equilibrium satisfies (A0) and (P0) exactly when type $0$ sends $0$, types $2$ and $4$ send
   $4$, and the reward scheme is $(0, 2, 3)$;
3. the profile in which types $0$ and $4$ send $0$, type $2$ sends $4$, and the reward scheme is
   $(2, 2, 2)$ is an equilibrium that satisfies (P0) but not (A0), and its outcome $(2, 2, 2)$ has
   $H(2, 2, 2) < H(0, 3, 3)$.

Source: derived here, for Example 6 (Appendix B.4, pp. 709–710) of S. Hart, I. Kremer and
M. Perry, "Evidence games: truth and commitment", *American Economic Review* 107(3) (2017),
690–713 (the published version, read), which is stated there as an example of an equilibrium that
does not satisfy (A0) and whose outcome differs from the unique optimal mechanism outcome. -/
theorem outcome_ne_of_not_satisfiesA0 :
    (∀ π, G.IsOptimalMechanismOutcome π ↔ π = ![0, 3, 3]) ∧
    (∀ σ ρ, G.IsEquilibrium σ ρ ∧ G.SatisfiesA0 σ ρ ∧ G.SatisfiesP0 σ ρ ↔
      σ = ![![1, 0, 0], ![0, 0, 1], ![0, 0, 1]] ∧ ρ = ![0, 2, 3]) ∧
    G.IsEquilibrium ![![1, 0, 0], ![0, 0, 1], ![1, 0, 0]] ![2, 2, 2] ∧
    G.SatisfiesP0 ![![1, 0, 0], ![0, 0, 1], ![1, 0, 0]] ![2, 2, 2] ∧
    ¬ G.SatisfiesA0 ![![1, 0, 0], ![0, 0, 1], ![1, 0, 0]] ![2, 2, 2] ∧
    G.outcome ![2, 2, 2] = ![2, 2, 2] ∧
    G.expectedPayoff ![2, 2, 2] < G.expectedPayoff ![0, 3, 3] := by
  have hm : ∀ {t r : Fin 3},
      r ∈ G.messages t ↔ r ∈ (![{0}, {0, 1, 2}, {0, 2}] : Fin 3 → Finset (Fin 3)) t :=
    fun {t r} => by rw [hL]
  have hmp := messageProb_three G hp
  have hv : ∀ s, G.typeValue s = ![0, 2, 4] s := G.typeValue_eq hh
  have hH := expectedPayoff_three G hp hh
  have hIC := exists_outcome_eq_iff_three G hL
  -- A strategy, from its rows.
  have hstrat : ∀ σ : Fin 3 → Fin 3 → ℝ, (∀ t s, 0 ≤ σ t s) → (∀ t, ∑ s, σ t s = 1) →
      (∀ t s, s ∉ (![{0}, {0, 1, 2}, {0, 2}] : Fin 3 → Finset (Fin 3)) t → σ t s = 0) →
      G.IsStrategy σ :=
    fun σ h0 h1 h2 t => ⟨⟨h0 t, h1 t⟩, fun s hs => h2 t s (by rwa [hm] at hs)⟩
  -- Condition (A), from the available messages and their rewards.
  have hAof : ∀ (σ : Fin 3 → Fin 3 → ℝ) (ρ : Fin 3 → ℝ), (∀ t s, σ t s ≠ 0 →
      s ∈ (![{0}, {0, 1, 2}, {0, 2}] : Fin 3 → Finset (Fin 3)) t ∧
        ∀ r ∈ (![{0}, {0, 1, 2}, {0, 2}] : Fin 3 → Finset (Fin 3)) t, ρ r ≤ ρ s) →
      ∀ t s, 0 < σ t s → ρ s = G.outcome ρ t := fun σ ρ h t s hts => by
    obtain ⟨h1, h2⟩ := h t s hts.ne'
    exact G.eq_outcome_of_forall_le (hm.2 h1) fun r hr => h2 r (hm.1 hr)
  refine ⟨fun π => ⟨fun ⟨hπ, hmax⟩ => ?_, fun h => ?_⟩, fun σ ρ => ⟨fun ⟨hE, hA0, hP0⟩ =>
    eq_of_satisfiesA0_three G hp hL hh hE hA0 hP0, fun ⟨hσ, hρ⟩ => ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · -- An optimal outcome is at least as good as `(0, 3, 3)`, which is the best (IC) vector.
    obtain ⟨h1, h2, h3⟩ := (hIC π).1 hπ
    obtain ⟨ρ', hρ'⟩ := (hIC ![0, 3, 3]).2 (by norm_num)
    have hle := hmax ρ'
    rw [hρ', hH, hH] at hle
    rw [show (![0, 3, 3] : Fin 3 → ℝ) 0 = 0 from rfl, show (![0, 3, 3] : Fin 3 → ℝ) 1 = 3 from rfl,
      show (![0, 3, 3] : Fin 3 → ℝ) 2 = 3 from rfl] at hle
    have hsq : π 0 ^ 2 + (π 1 - 3) ^ 2 + (π 2 - 3) ^ 2 + 2 * (π 1 - π 2) ≤ 0 := by nlinarith
    have e0 : π 0 ^ 2 = 0 := by
      nlinarith [sq_nonneg (π 1 - 3), sq_nonneg (π 2 - 3), sq_nonneg (π 0)]
    have e1 : (π 1 - 3) ^ 2 = 0 := by
      nlinarith [sq_nonneg (π 1 - 3), sq_nonneg (π 2 - 3), sq_nonneg (π 0)]
    have e2 : (π 2 - 3) ^ 2 = 0 := by
      nlinarith [sq_nonneg (π 1 - 3), sq_nonneg (π 2 - 3), sq_nonneg (π 0)]
    have f0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 e0
    have f1 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 e1
    have f2 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 e2
    funext t
    fin_cases t <;> simp <;> linarith
  · subst h
    refine ⟨(hIC _).2 (by norm_num), fun ρ => ?_⟩
    obtain ⟨h1, h2, h3⟩ := (hIC (G.outcome ρ)).1 ⟨ρ, rfl⟩
    rw [hH, hH]
    simp
    nlinarith [sq_nonneg (G.outcome ρ 0), sq_nonneg (G.outcome ρ 1 - 3),
      sq_nonneg (G.outcome ρ 2 - 3)]
  · -- The profile is an equilibrium satisfying (A0) and (P0).
    subst hσ hρ
    refine ⟨⟨hstrat _ (fun t s => ?_) (fun t => ?_) (fun t s hs => ?_), hAof _ _ fun t s hts => ?_,
      fun s hs => ?_⟩, fun t ht => ?_, fun s hs => ?_⟩
    · fin_cases t <;> fin_cases s <;> simp
    · fin_cases t <;> simp [Fin.sum_univ_three]
    · fin_cases t <;> fin_cases s <;> simp at hs ⊢
    · fin_cases t <;> fin_cases s <;> simp at hts ⊢
      norm_num
    · refine eq_value_three G hp hh hs ?_
      fin_cases s <;> simp [hmp] at hs ⊢
      norm_num
    · fin_cases t
      · simp
      · exfalso
        have h := G.le_outcome ![0, 2, 3] (hm.2 (by decide) : (2 : Fin 3) ∈ G.messages 1)
        have ht' : (2 : ℝ) = G.outcome ![0, 2, 3] 1 := by simpa using ht
        simp at h
        linarith
      · simp
    · rw [hv]
      fin_cases s <;> simp [hmp] at hs ⊢
  · -- The other equilibrium: every reward is `2`.
    refine ⟨hstrat _ (fun t s => ?_) (fun t => ?_) (fun t s hs => ?_), hAof _ _ fun t s hts => ?_,
      fun s hs => ?_⟩
    · fin_cases t <;> fin_cases s <;> simp
    · fin_cases t <;> simp [Fin.sum_univ_three]
    · fin_cases t <;> fin_cases s <;> simp at hs ⊢
    · fin_cases t <;> fin_cases s <;> simp at hts ⊢
    · refine eq_value_three G hp hh hs ?_
      fin_cases s <;> simp [hmp] at hs ⊢
      norm_num
  · intro s hs
    rw [hv]
    fin_cases s <;> simp [hmp] at hs ⊢
  · intro hA0
    have h := hA0 1 (G.eq_outcome_of_forall_le (G.mem_messages_self 1) fun r _ => by
      fin_cases r <;> simp)
    simp at h
  · funext t
    exact (G.eq_outcome_of_forall_le (G.mem_messages_self t) fun r _ => by
      fin_cases r <;> fin_cases t <;> simp).symm
  · rw [hH, hH]
    norm_num

end WithoutA0


section WeakerP0

variable (G : EvidenceGame (Fin 4)) (hp : ∀ t, G.prior t = 1 / 4)
  (hL : G.messages = ![{0, 1, 2, 3}, {1}, {1, 2}, {1, 3}])
  (hh : ∀ t x, G.payoff t x = -(x - ![0, 3, 10, 11] t) ^ 2)

include hL in
-- (IC) for the four types: types `3`, `10` and `11` get at most type `0`, and type `3` at most
-- types `10` and `11`.
private theorem exists_outcome_eq_iff_four (π : Fin 4 → ℝ) :
    (∃ ρ, G.outcome ρ = π) ↔
      π 1 ≤ π 0 ∧ π 2 ≤ π 0 ∧ π 3 ≤ π 0 ∧ π 1 ≤ π 2 ∧ π 1 ≤ π 3 := by
  rw [G.exists_outcome_eq_iff, hL]
  constructor
  · intro h
    exact ⟨h 0 1 (by decide), h 0 2 (by decide), h 0 3 (by decide), h 2 1 (by decide),
      h 3 1 (by decide)⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩ t s hs
    fin_cases t <;> fin_cases s <;> simp at hs ⊢ <;> linarith

include hp hh in
private theorem expectedPayoff_four (π : Fin 4 → ℝ) :
    G.expectedPayoff π = -(π 0 ^ 2 + (π 1 - 3) ^ 2 + (π 2 - 10) ^ 2 + (π 3 - 11) ^ 2) / 4 := by
  simp only [expectedPayoff, Fin.sum_univ_four, hp, hh]
  simp
  ring

include hp in
private theorem messageProb_four (σ : Fin 4 → Fin 4 → ℝ) (s : Fin 4) :
    G.messageProb σ s = (σ 0 s + σ 1 s + σ 2 s + σ 3 s) / 4 := by
  simp only [messageProb, finiteEvidence, Fin.sum_univ_four, hp]
  ring

include hp hh in
private theorem mul_messageProb_four {σ : Fin 4 → Fin 4 → ℝ} {ρ : Fin 4 → ℝ} {s : Fin 4}
    (hP : ρ s = G.value (G.posterior σ s)) (hs : 0 < G.messageProb σ s) :
    ρ s * (σ 0 s + σ 1 s + σ 2 s + σ 3 s) = 3 * σ 1 s + 10 * σ 2 s + 11 * σ 3 s := by
  have h := G.mul_messageProb_eq hh hP hs
  rw [messageProb_four G hp] at h
  simp only [Fin.sum_univ_four, hp] at h
  simp at h
  linarith

include hp hh in
private theorem eq_value_four {σ : Fin 4 → Fin 4 → ℝ} {ρ : Fin 4 → ℝ} {s : Fin 4}
    (hs : 0 < G.messageProb σ s)
    (h : ρ s * (σ 0 s + σ 1 s + σ 2 s + σ 3 s) = 3 * σ 1 s + 10 * σ 2 s + 11 * σ 3 s) :
    ρ s = G.value (G.posterior σ s) := by
  refine G.eq_value_of_mul_messageProb_eq hh hs ?_
  rw [messageProb_four G hp]
  simp only [Fin.sum_univ_four, hp]
  simp
  linarith

include hp hL hh in
-- An equilibrium satisfying (A0) and (P0) has type `0` send `10` and `11` with probabilities `3/7`
-- and `4/7`, every other type reveal itself, and the reward scheme `(0, 3, 7, 7)`.
private theorem eq_of_satisfiesA0_four {σ : Fin 4 → Fin 4 → ℝ} {ρ : Fin 4 → ℝ}
    (hE : G.IsEquilibrium σ ρ) (hA0 : G.SatisfiesA0 σ ρ) (hP0 : G.SatisfiesP0 σ ρ) :
    σ = ![![0, 0, 3 / 7, 4 / 7], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]] ∧
      ρ = ![0, 3, 7, 7] := by
  have hσ := hE.1
  have hnn : ∀ t s, 0 ≤ σ t s := fun t s => (hσ t).1.1 s
  have hsum : ∀ t, σ t 0 + σ t 1 + σ t 2 + σ t 3 = 1 := fun t => by
    have h := (hσ t).1.2
    rwa [Fin.sum_univ_four] at h
  have hz : ∀ t s, s ∉ G.messages t → σ t s = 0 := fun t s => (hσ t).2 s
  have h10 : σ 1 0 = 0 := hz 1 0 (by rw [hL]; decide)
  have h12 : σ 1 2 = 0 := hz 1 2 (by rw [hL]; decide)
  have h13 : σ 1 3 = 0 := hz 1 3 (by rw [hL]; decide)
  have h20 : σ 2 0 = 0 := hz 2 0 (by rw [hL]; decide)
  have h23 : σ 2 3 = 0 := hz 2 3 (by rw [hL]; decide)
  have h30 : σ 3 0 = 0 := hz 3 0 (by rw [hL]; decide)
  have h32 : σ 3 2 = 0 := hz 3 2 (by rw [hL]; decide)
  have h11 : σ 1 1 = 1 := by linarith [hsum 1]
  have hmp := messageProb_four G hp σ
  have hv : ∀ s, G.typeValue s = ![0, 3, 10, 11] s := G.typeValue_eq hh
  have hA : ∀ {t s r : Fin 4}, 0 < σ t s → r ∈ G.messages t → ρ r ≤ ρ s :=
    fun hts hr => G.le_of_isEquilibrium hE hts hr
  have hP : ∀ {s : Fin 4}, 0 < G.messageProb σ s →
      ρ s * (σ 0 s + σ 1 s + σ 2 s + σ 3 s) = 3 * σ 1 s + 10 * σ 2 s + 11 * σ 3 s :=
    fun hs => mul_messageProb_four G hp hh (hE.2.2 _ hs) hs
  have hm : ∀ {t r : Fin 4}, r ∈ G.messages t ↔
      r ∈ (![{0, 1, 2, 3}, {1}, {1, 2}, {1, 3}] : Fin 4 → Finset (Fin 4)) t :=
    fun {t r} => by rw [hL]
  -- Message `0` is available to type `0` only, so its reward is `0`.
  have hρ0 : ρ 0 = 0 := by
    rcases (hnn 0 0).lt_or_eq with h | h
    · have h' := hP (s := 0) (by rw [hmp]; linarith)
      rw [h10, h20, h30] at h'
      have : ρ 0 * σ 0 0 = 0 * σ 0 0 := by linarith
      exact mul_right_cancel₀ h.ne' this
    · rw [hP0 0 (by rw [hmp, h10, h20, h30, ← h]; ring), hv]
      simp
  -- Message `3` is sent by type `3`.
  have hρ1 : ρ 1 * (σ 0 1 + 1 + σ 2 1 + σ 3 1) = 3 + 10 * σ 2 1 + 11 * σ 3 1 := by
    have h := hP (s := 1) (by rw [hmp, h11]; linarith [hnn 0 1, hnn 2 1, hnn 3 1])
    rw [h11] at h
    linarith
  have hρ1pos : 0 < ρ 1 := by
    have := hnn 0 1
    have := hnn 2 1
    have := hnn 3 1
    by_contra hcon
    push Not at hcon
    nlinarith
  have h21le : σ 2 1 ≤ 1 := by linarith [hsum 2, hnn 2 2]
  have h31le : σ 3 1 ≤ 1 := by linarith [hsum 3, hnn 3 3]
  have hD : 0 < σ 0 1 + 1 + σ 2 1 + σ 3 1 := by linarith [hnn 0 1, hnn 2 1, hnn 3 1]
  -- Type `10` reveals itself.
  have h22 : σ 2 2 = 1 := by
    by_cases hle : ρ 1 ≤ ρ 2
    · refine hA0 2 (G.eq_outcome_of_forall_le (G.mem_messages_self 2) fun r hr => ?_)
      rw [hm] at hr
      have hr' : r = 1 ∨ r = 2 := by simpa using hr
      rcases hr' with rfl | rfl
      · exact hle
      · exact le_rfl
    · push Not at hle
      exfalso
      have hkk : σ 2 2 = 0 := by
        rcases (hnn 2 2).lt_or_eq with h | h
        · have := hA h (hm.2 (by decide) : (1 : Fin 4) ∈ G.messages 2)
          linarith
        · exact h.symm
      rcases (hnn 0 2).lt_or_eq with h0k | h0k
      · have h' := hP (s := 2) (by rw [hmp]; linarith [hnn 1 2, hnn 2 2, hnn 3 2])
        rw [h12, hkk, h32] at h'
        have hρk : ρ 2 = 0 := by
          rcases mul_eq_zero.1 (show ρ 2 * σ 0 2 = 0 by linarith) with h | h
          · exact h
          · linarith
        have := hA h0k (hm.2 (by decide) : (1 : Fin 4) ∈ G.messages 0)
        linarith
      · have hρk : ρ 2 = 10 := by
          rw [hP0 2 (by rw [hmp, h12, hkk, h32, ← h0k]; ring), hv]
          simp
        rw [hρk] at hle
        nlinarith [mul_pos (sub_pos.2 hle) hD, hnn 0 1, hnn 2 1, hnn 3 1]
  -- Type `11` reveals itself.
  have h33 : σ 3 3 = 1 := by
    by_cases hle : ρ 1 ≤ ρ 3
    · refine hA0 3 (G.eq_outcome_of_forall_le (G.mem_messages_self 3) fun r hr => ?_)
      rw [hm] at hr
      have hr' : r = 1 ∨ r = 3 := by simpa using hr
      rcases hr' with rfl | rfl
      · exact hle
      · exact le_rfl
    · push Not at hle
      exfalso
      have hkk : σ 3 3 = 0 := by
        rcases (hnn 3 3).lt_or_eq with h | h
        · have := hA h (hm.2 (by decide) : (1 : Fin 4) ∈ G.messages 3)
          linarith
        · exact h.symm
      rcases (hnn 0 3).lt_or_eq with h0k | h0k
      · have h' := hP (s := 3) (by rw [hmp]; linarith [hnn 1 3, hnn 2 3, hnn 3 3])
        rw [h13, h23, hkk] at h'
        have hρk : ρ 3 = 0 := by
          rcases mul_eq_zero.1 (show ρ 3 * σ 0 3 = 0 by linarith) with h | h
          · exact h
          · linarith
        have := hA h0k (hm.2 (by decide) : (1 : Fin 4) ∈ G.messages 0)
        linarith
      · have hρk : ρ 3 = 11 := by
          rw [hP0 3 (by rw [hmp, h13, h23, hkk, ← h0k]; ring), hv]
          simp
        rw [hρk] at hle
        nlinarith [mul_pos (sub_pos.2 hle) hD, hnn 0 1, hnn 2 1, hnn 3 1]
  have h21 : σ 2 1 = 0 := by linarith [hsum 2]
  have h31 : σ 3 1 = 0 := by linarith [hsum 3]
  rw [h21, h31] at hρ1
  -- Messages `10` and `11` are sent by their types.
  have hρ2 : ρ 2 * (σ 0 2 + 1) = 10 := by
    have h := hP (s := 2) (by rw [hmp, h22]; linarith [hnn 0 2, hnn 1 2, hnn 3 2])
    rw [h12, h22, h32] at h
    linarith
  have hρ3 : ρ 3 * (σ 0 3 + 1) = 11 := by
    have h := hP (s := 3) (by rw [hmp, h33]; linarith [hnn 0 3, hnn 1 3, hnn 2 3])
    rw [h13, h23, h33] at h
    linarith
  have h02le : σ 0 2 ≤ 1 := by linarith [hsum 0, hnn 0 0, hnn 0 1, hnn 0 3]
  have h03le : σ 0 3 ≤ 1 := by linarith [hsum 0, hnn 0 0, hnn 0 1, hnn 0 2]
  have hρ2ge : 5 ≤ ρ 2 := by nlinarith [hnn 0 2]
  have hρ1le : ρ 1 ≤ 3 := by nlinarith [hnn 0 1]
  -- Type `0` sends neither `0` nor `3`.
  have h01 : σ 0 1 = 0 := by
    rcases (hnn 0 1).lt_or_eq with h | h
    · have := hA h (hm.2 (by decide) : (2 : Fin 4) ∈ G.messages 0)
      linarith
    · exact h.symm
  have h00 : σ 0 0 = 0 := by
    rcases (hnn 0 0).lt_or_eq with h | h
    · have := hA h (hm.2 (by decide) : (2 : Fin 4) ∈ G.messages 0)
      linarith
    · exact h.symm
  have hab : σ 0 2 + σ 0 3 = 1 := by linarith [hsum 0]
  rw [h01] at hρ1
  -- Type `0` mixes between `10` and `11`, which makes their rewards equal.
  have h02pos : 0 < σ 0 2 := by
    rcases (hnn 0 2).lt_or_eq with h | h
    · exact h
    · exfalso
      have h03 : σ 0 3 = 1 := by linarith
      rw [← h] at hρ2
      rw [h03] at hρ3
      have := hA (by rw [h03]; norm_num : (0 : ℝ) < σ 0 3)
        (hm.2 (by decide) : (2 : Fin 4) ∈ G.messages 0)
      linarith
  have h03pos : 0 < σ 0 3 := by
    rcases (hnn 0 3).lt_or_eq with h | h
    · exact h
    · exfalso
      have h02 : σ 0 2 = 1 := by linarith
      rw [← h] at hρ3
      rw [h02] at hρ2
      have := hA (by rw [h02]; norm_num : (0 : ℝ) < σ 0 2)
        (hm.2 (by decide) : (3 : Fin 4) ∈ G.messages 0)
      linarith
  have hle23 := hA h02pos (hm.2 (by decide) : (3 : Fin 4) ∈ G.messages 0)
  have hle32 := hA h03pos (hm.2 (by decide) : (2 : Fin 4) ∈ G.messages 0)
  have heq : ρ 2 = ρ 3 := le_antisymm hle32 hle23
  have hρ7 : ρ 2 = 7 := by
    rw [← heq] at hρ3
    nlinarith
  have h02 : σ 0 2 = 3 / 7 := by
    rw [hρ7] at hρ2
    linarith
  have h03 : σ 0 3 = 4 / 7 := by linarith
  have hρ1' : ρ 1 = 3 := by linarith
  refine ⟨?_, ?_⟩
  · funext t s
    fin_cases t <;> fin_cases s <;>
      simp [h00, h01, h02, h03, h10, h11, h12, h13, h20, h21, h22, h23, h30, h31, h32, h33]
  · funext s
    fin_cases s <;> simp <;> linarith

include hp hL hh in
/-- **An equilibrium with conditional values at unused messages and a non-optimal outcome.**
Consider an evidence game with four equally likely types, with values $0$, $3$, $10$ and $11$, in
which the principal's payoff from rewarding the type of value $t$ with $x$ is $-(x - t)^2$, and the
messages available to the types of values $0$, $3$, $10$ and $11$ are $L(0) = \{0, 3, 10, 11\}$,
$L(3) = \{3\}$, $L(10) = \{3, 10\}$ and $L(11) = \{3, 11\}$, a message being named by the value of
its type. Reward schemes, strategies and outcomes list the types in increasing order of value, and
an outcome $\pi$ gives the principal the expected payoff $H(\pi) = -\tfrac14 \sum_t (\pi_t - t)^2$.
The value of a belief on the types is the reward that maximizes the principal's expected payoff
under it. Condition (A0) asks that a type for which its own message is a best available message
send it for sure, and (P0) that a message that no type sends be rewarded with the value of its
type. Then:

1. an equilibrium satisfies (A0) and (P0) exactly when type $0$ sends $10$ and $11$ with
   probabilities $\tfrac37$ and $\tfrac47$, every other type sends its own message, and the reward
   scheme is $(0, 3, 7, 7)$;
2. the outcome of that reward scheme is $(7, 3, 7, 7)$, which is the unique optimal mechanism
   outcome;
3. the profile in which every type sends $3$ and the reward scheme is $(0, 6, 5, \tfrac{11}{2})$ is
   an equilibrium that satisfies (A0), it rewards each message $s$ that no type sends with the value
   of the prior conditioned on the set $\{r : s \in L(r)\}$ of types that can send $s$, and its
   outcome is $(6, 6, 6, 6)$.

Source: derived here, for Example 7 (Appendix B.5, p. 710) of S. Hart, I. Kremer and M. Perry,
"Evidence games: truth and commitment", *American Economic Review* 107(3) (2017), 690–713 (the
published version, read), which is stated there as an example in which replacing (P0) by the
conditional value of the types that can send an unused message does not make an equilibrium's
outcome the optimal mechanism outcome. -/
theorem outcome_ne_of_conditionalValue :
    (∀ σ ρ, G.IsEquilibrium σ ρ ∧ G.SatisfiesA0 σ ρ ∧ G.SatisfiesP0 σ ρ ↔
      σ = ![![0, 0, 3 / 7, 4 / 7], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]] ∧
        ρ = ![0, 3, 7, 7]) ∧
    G.outcome ![0, 3, 7, 7] = ![7, 3, 7, 7] ∧
    (∀ π, G.IsOptimalMechanismOutcome π ↔ π = ![7, 3, 7, 7]) ∧
    G.IsEquilibrium ![![0, 1, 0, 0], ![0, 1, 0, 0], ![0, 1, 0, 0], ![0, 1, 0, 0]]
      ![0, 6, 5, 11 / 2] ∧
    G.SatisfiesA0 ![![0, 1, 0, 0], ![0, 1, 0, 0], ![0, 1, 0, 0], ![0, 1, 0, 0]]
      ![0, 6, 5, 11 / 2] ∧
    (∀ s, G.messageProb ![![0, 1, 0, 0], ![0, 1, 0, 0], ![0, 1, 0, 0], ![0, 1, 0, 0]] s = 0 →
      (![0, 6, 5, 11 / 2] : Fin 4 → ℝ) s = G.setValue {r | s ∈ G.messages r}) ∧
    G.outcome ![0, 6, 5, 11 / 2] = ![6, 6, 6, 6] := by
  have hm : ∀ {t r : Fin 4}, r ∈ G.messages t ↔
      r ∈ (![{0, 1, 2, 3}, {1}, {1, 2}, {1, 3}] : Fin 4 → Finset (Fin 4)) t :=
    fun {t r} => by rw [hL]
  have hmp := messageProb_four G hp
  have hv : ∀ s, G.typeValue s = ![0, 3, 10, 11] s := G.typeValue_eq hh
  have hH := expectedPayoff_four G hp hh
  have hIC := exists_outcome_eq_iff_four G hL
  -- A strategy, from its rows.
  have hstrat : ∀ σ : Fin 4 → Fin 4 → ℝ, (∀ t s, 0 ≤ σ t s) → (∀ t, ∑ s, σ t s = 1) →
      (∀ t s, s ∉ (![{0, 1, 2, 3}, {1}, {1, 2}, {1, 3}] : Fin 4 → Finset (Fin 4)) t →
        σ t s = 0) → G.IsStrategy σ :=
    fun σ h0 h1 h2 t => ⟨⟨h0 t, h1 t⟩, fun s hs => h2 t s (by rwa [hm] at hs)⟩
  -- Condition (A), from the available messages and their rewards.
  have hAof : ∀ (σ : Fin 4 → Fin 4 → ℝ) (ρ : Fin 4 → ℝ), (∀ t s, σ t s ≠ 0 →
      s ∈ (![{0, 1, 2, 3}, {1}, {1, 2}, {1, 3}] : Fin 4 → Finset (Fin 4)) t ∧
        ∀ r ∈ (![{0, 1, 2, 3}, {1}, {1, 2}, {1, 3}] : Fin 4 → Finset (Fin 4)) t, ρ r ≤ ρ s) →
      ∀ t s, 0 < σ t s → ρ s = G.outcome ρ t := fun σ ρ h t s hts => by
    obtain ⟨h1, h2⟩ := h t s hts.ne'
    exact G.eq_outcome_of_forall_le (hm.2 h1) fun r hr => h2 r (hm.1 hr)
  -- The outcome of a reward scheme, from a best available message of each type.
  have houtof : ∀ (ρ π : Fin 4 → ℝ) (best : Fin 4 → Fin 4), (∀ t, best t ∈
      (![{0, 1, 2, 3}, {1}, {1, 2}, {1, 3}] : Fin 4 → Finset (Fin 4)) t ∧ ρ (best t) = π t ∧
        ∀ r ∈ (![{0, 1, 2, 3}, {1}, {1, 2}, {1, 3}] : Fin 4 → Finset (Fin 4)) t,
          ρ r ≤ ρ (best t)) → G.outcome ρ = π := fun ρ π best h => by
    funext t
    obtain ⟨h1, h2, h3⟩ := h t
    rw [← h2]
    exact (G.eq_outcome_of_forall_le (hm.2 h1) fun r hr => h3 r (hm.1 hr)).symm
  have hout : G.outcome ![0, 3, 7, 7] = ![7, 3, 7, 7] :=
    houtof _ _ ![2, 1, 2, 3] fun t => by
      fin_cases t <;> simp <;> norm_num
  refine ⟨fun σ ρ => ⟨fun ⟨hE, hA0, hP0⟩ => eq_of_satisfiesA0_four G hp hL hh hE hA0 hP0,
    fun ⟨hσ, hρ⟩ => ?_⟩, hout, fun π => ⟨fun ⟨hπ, hmax⟩ => ?_, fun h => ?_⟩, ?_, ?_, ?_, ?_⟩
  · -- The profile is an equilibrium satisfying (A0) and (P0).
    subst hσ hρ
    refine ⟨⟨hstrat _ (fun t s => ?_) (fun t => ?_) (fun t s hs => ?_), hAof _ _ fun t s hts => ?_,
      fun s hs => ?_⟩, fun t ht => ?_, fun s hs => ?_⟩
    · fin_cases t <;> fin_cases s <;> simp <;> norm_num
    · fin_cases t <;> simp [Fin.sum_univ_four]
      norm_num
    · fin_cases t <;> fin_cases s <;> simp at hs ⊢
    · fin_cases t <;> fin_cases s <;> simp at hts ⊢ <;> norm_num
    · refine eq_value_four G hp hh hs ?_
      fin_cases s <;> simp [hmp] at hs ⊢ <;> norm_num
    · fin_cases t
      · exfalso
        have h := G.le_outcome ![0, 3, 7, 7] (hm.2 (by decide) : (2 : Fin 4) ∈ G.messages 0)
        have ht' : (0 : ℝ) = G.outcome ![0, 3, 7, 7] 0 := by simpa using ht
        simp at h
        linarith
      · simp
      · simp
      · simp
    · rw [hv]
      fin_cases s <;> simp [hmp] at hs ⊢ <;> norm_num at hs
  · -- An optimal outcome is at least as good as `(7, 3, 7, 7)`, which is the best (IC) vector.
    obtain ⟨h1, h2, h3, h4, h5⟩ := (hIC π).1 hπ
    have hle := hmax ![0, 3, 7, 7]
    rw [hout, hH, hH] at hle
    rw [show (![7, 3, 7, 7] : Fin 4 → ℝ) 0 = 7 from rfl,
      show (![7, 3, 7, 7] : Fin 4 → ℝ) 1 = 3 from rfl,
      show (![7, 3, 7, 7] : Fin 4 → ℝ) 2 = 7 from rfl,
      show (![7, 3, 7, 7] : Fin 4 → ℝ) 3 = 7 from rfl] at hle
    have hsq : (π 0 - 7) ^ 2 + (π 1 - 3) ^ 2 + (π 2 - 7) ^ 2 + (π 3 - 7) ^ 2 +
        6 * (π 0 - π 2) + 8 * (π 0 - π 3) ≤ 0 := by nlinarith
    have e0 : (π 0 - 7) ^ 2 = 0 := by
      nlinarith [sq_nonneg (π 0 - 7), sq_nonneg (π 1 - 3), sq_nonneg (π 2 - 7), sq_nonneg (π 3 - 7)]
    have e1 : (π 1 - 3) ^ 2 = 0 := by
      nlinarith [sq_nonneg (π 0 - 7), sq_nonneg (π 1 - 3), sq_nonneg (π 2 - 7), sq_nonneg (π 3 - 7)]
    have e2 : (π 2 - 7) ^ 2 = 0 := by
      nlinarith [sq_nonneg (π 0 - 7), sq_nonneg (π 1 - 3), sq_nonneg (π 2 - 7), sq_nonneg (π 3 - 7)]
    have e3 : (π 3 - 7) ^ 2 = 0 := by
      nlinarith [sq_nonneg (π 0 - 7), sq_nonneg (π 1 - 3), sq_nonneg (π 2 - 7), sq_nonneg (π 3 - 7)]
    have f0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 e0
    have f1 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 e1
    have f2 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 e2
    have f3 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 e3
    funext t
    fin_cases t <;> simp <;> linarith
  · subst h
    refine ⟨⟨_, hout⟩, fun ρ => ?_⟩
    obtain ⟨h1, h2, h3, h4, h5⟩ := (hIC (G.outcome ρ)).1 ⟨ρ, rfl⟩
    rw [hH, hH]
    simp
    nlinarith [sq_nonneg (G.outcome ρ 0 - 7), sq_nonneg (G.outcome ρ 1 - 3),
      sq_nonneg (G.outcome ρ 2 - 7), sq_nonneg (G.outcome ρ 3 - 7)]
  · -- The uninformative equilibrium.
    refine ⟨hstrat _ (fun t s => ?_) (fun t => ?_) (fun t s hs => ?_), hAof _ _ fun t s hts => ?_,
      fun s hs => ?_⟩
    · fin_cases t <;> fin_cases s <;> simp
    · fin_cases t <;> simp [Fin.sum_univ_four]
    · fin_cases t <;> fin_cases s <;> simp at hs ⊢
    · fin_cases t <;> fin_cases s <;> simp at hts ⊢ <;> norm_num
    · refine eq_value_four G hp hh hs ?_
      fin_cases s <;> simp [hmp] at hs ⊢
      norm_num
  · intro t ht
    fin_cases t
    · exfalso
      have h := G.le_outcome ![0, 6, 5, 11 / 2] (hm.2 (by decide) : (1 : Fin 4) ∈ G.messages 0)
      have ht' : (0 : ℝ) = G.outcome ![0, 6, 5, 11 / 2] 0 := by simpa using ht
      simp at h
      linarith
    · simp
    · exfalso
      have h := G.le_outcome ![0, 6, 5, 11 / 2] (hm.2 (by decide) : (1 : Fin 4) ∈ G.messages 2)
      have ht' : (5 : ℝ) = G.outcome ![0, 6, 5, 11 / 2] 2 := by simpa using ht
      simp at h
      linarith
    · exfalso
      have h := G.le_outcome ![0, 6, 5, 11 / 2] (hm.2 (by decide) : (1 : Fin 4) ∈ G.messages 3)
      have ht' : (11 / 2 : ℝ) = G.outcome ![0, 6, 5, 11 / 2] 3 := by simpa using ht
      simp at h
      linarith
  · intro s hs
    have hR : ∀ s : Fin 4, ({r | s ∈ G.messages r} : Finset (Fin 4)) =
        ({r | s ∈ (![{0, 1, 2, 3}, {1}, {1, 2}, {1, 3}] : Fin 4 → Finset (Fin 4)) r} :
          Finset (Fin 4)) := fun s => by
      ext r
      simp only [mem_filter, mem_univ, true_and]
      exact hm
    have hR0 : ({r | (0 : Fin 4) ∈ G.messages r} : Finset (Fin 4)) = {0} := by
      rw [hR]
      decide
    have hR2 : ({r | (2 : Fin 4) ∈ G.messages r} : Finset (Fin 4)) = {0, 2} := by
      rw [hR]
      decide
    have hR3 : ({r | (3 : Fin 4) ∈ G.messages r} : Finset (Fin 4)) = {0, 3} := by
      rw [hR]
      decide
    fin_cases s
    · change (![0, 6, 5, 11 / 2] : Fin 4 → ℝ) 0 = G.setValue {r | (0 : Fin 4) ∈ G.messages r}
      rw [hR0, G.setValue_eq hh (singleton_nonempty _)]
      simp [hp]
    · simp [hmp] at hs
      norm_num at hs
    · change (![0, 6, 5, 11 / 2] : Fin 4 → ℝ) 2 = G.setValue {r | (2 : Fin 4) ∈ G.messages r}
      rw [hR2, G.setValue_eq hh (insert_nonempty _ _)]
      simp [hp]
      norm_num
    · change (![0, 6, 5, 11 / 2] : Fin 4 → ℝ) 3 = G.setValue {r | (3 : Fin 4) ∈ G.messages r}
      rw [hR3, G.setValue_eq hh (insert_nonempty _ _)]
      simp [hp]
      norm_num
  · exact houtof _ _ ![1, 1, 1, 1] fun t => by
      fin_cases t <;> simp <;> norm_num

end WeakerP0


section WithoutBoost

variable (G : EvidenceGame (Fin 4)) (hp : ∀ t, G.prior t = 1 / 4)
  (hL : G.messages = ![{0, 2}, {0, 1, 2, 3}, {2}, {2, 3}])
  (hh : ∀ t x, G.payoff t x = -(x - ![0, 2, 4, 6] t) ^ 2)

include hL in
-- (IC) for the four types: type `4` gets at most types `0` and `6`, and type `2` at least every
-- other type.
private theorem exists_outcome_eq_iff_boost (π : Fin 4 → ℝ) :
    (∃ ρ, G.outcome ρ = π) ↔
      π 2 ≤ π 0 ∧ π 0 ≤ π 1 ∧ π 2 ≤ π 1 ∧ π 3 ≤ π 1 ∧ π 2 ≤ π 3 := by
  rw [G.exists_outcome_eq_iff, hL]
  constructor
  · intro h
    exact ⟨h 0 2 (by decide), h 1 0 (by decide), h 1 2 (by decide), h 1 3 (by decide),
      h 3 2 (by decide)⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩ t s hs
    fin_cases t <;> fin_cases s <;> simp at hs ⊢ <;> linarith

include hp hh in
private theorem expectedPayoff_boost (π : Fin 4 → ℝ) :
    G.expectedPayoff π = -(π 0 ^ 2 + (π 1 - 2) ^ 2 + (π 2 - 4) ^ 2 + (π 3 - 6) ^ 2) / 4 := by
  simp only [expectedPayoff, Fin.sum_univ_four, hp, hh]
  simp
  ring

include hp hL hh in
/-- **The optimal mechanism outcome with two pieces of evidence.** Consider an evidence game with
four equally likely types, with values $0$, $2$, $4$ and $6$, in which the principal's payoff from
rewarding the type of value $t$ with $x$ is $-(x - t)^2$, and the messages available to the types
of values $0$, $2$, $4$ and $6$ are $L(0) = \{0, 4\}$, $L(2) = \{0, 2, 4, 6\}$, $L(4) = \{4\}$ and
$L(6) = \{4, 6\}$, a message being named by the value of its type. Outcomes list the types in
increasing order of value, and an outcome $\pi$ gives the principal the expected payoff
$H(\pi) = -\tfrac14 \sum_t (\pi_t - t)^2$. Then the unique optimal mechanism outcome is
$(2, 4, 2, 4)$.

Source: derived here, for Example 8 (Appendix B.6, pp. 710–711) of S. Hart, I. Kremer and
M. Perry, "Evidence games: truth and commitment", *American Economic Review* 107(3) (2017),
690–713 (the published version, read), which states there the unique optimal mechanism outcome of
this game, in which the type of value $4$ has no evidence, the types of values $0$ and $6$ have one
piece of evidence each, and the type of value $2$ has both. -/
theorem isOptimalMechanismOutcome_iff_twoPieces :
    ∀ π, G.IsOptimalMechanismOutcome π ↔ π = ![2, 4, 2, 4] := by
  have hH := expectedPayoff_boost G hp hh
  have hIC := exists_outcome_eq_iff_boost G hL
  intro π
  constructor
  · rintro ⟨hπ, hmax⟩
    obtain ⟨h1, h2, h3, h4, h5⟩ := (hIC π).1 hπ
    obtain ⟨ρ', hρ'⟩ := (hIC ![2, 4, 2, 4]).2 (by norm_num)
    have hle := hmax ρ'
    rw [hρ', hH, hH] at hle
    rw [show (![2, 4, 2, 4] : Fin 4 → ℝ) 0 = 2 from rfl,
      show (![2, 4, 2, 4] : Fin 4 → ℝ) 1 = 4 from rfl,
      show (![2, 4, 2, 4] : Fin 4 → ℝ) 2 = 2 from rfl,
      show (![2, 4, 2, 4] : Fin 4 → ℝ) 3 = 4 from rfl] at hle
    -- The squared distance is `16` plus nonnegative terms, which vanish only at `(2, 4, 2, 4)`.
    have hsq : (π 0 - 2) ^ 2 + (π 2 - 2) ^ 2 + (π 1 - 4) ^ 2 + (π 3 - 4) ^ 2 +
        4 * (π 0 - π 2) + 4 * (π 1 - π 3) ≤ 0 := by nlinarith
    have e0 : (π 0 - 2) ^ 2 = 0 := by
      nlinarith [sq_nonneg (π 0 - 2), sq_nonneg (π 1 - 4), sq_nonneg (π 2 - 2), sq_nonneg (π 3 - 4)]
    have e1 : (π 1 - 4) ^ 2 = 0 := by
      nlinarith [sq_nonneg (π 0 - 2), sq_nonneg (π 1 - 4), sq_nonneg (π 2 - 2), sq_nonneg (π 3 - 4)]
    have e2 : (π 2 - 2) ^ 2 = 0 := by
      nlinarith [sq_nonneg (π 0 - 2), sq_nonneg (π 1 - 4), sq_nonneg (π 2 - 2), sq_nonneg (π 3 - 4)]
    have e3 : (π 3 - 4) ^ 2 = 0 := by
      nlinarith [sq_nonneg (π 0 - 2), sq_nonneg (π 1 - 4), sq_nonneg (π 2 - 2), sq_nonneg (π 3 - 4)]
    have f0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 e0
    have f1 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 e1
    have f2 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 e2
    have f3 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 e3
    funext t
    fin_cases t <;> simp <;> linarith
  · rintro rfl
    refine ⟨(hIC _).2 (by norm_num), fun ρ => ?_⟩
    obtain ⟨h1, h2, h3, h4, h5⟩ := (hIC (G.outcome ρ)).1 ⟨ρ, rfl⟩
    rw [hH, hH]
    simp
    nlinarith [sq_nonneg (G.outcome ρ 0 - 2), sq_nonneg (G.outcome ρ 1 - 4),
      sq_nonneg (G.outcome ρ 2 - 2), sq_nonneg (G.outcome ρ 3 - 4)]

end WithoutBoost

end Domains.Economics.MechanismDesign.EvidenceGames
