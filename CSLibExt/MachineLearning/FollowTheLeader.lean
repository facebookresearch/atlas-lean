/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.FollowTheRegularizedLeader
public import MathlibExt.GameTheory.CumulativeBestResponse

/-!
# Follow the leader, be the leader, and fictitious play

A learner chooses one of `n` actions in each round `t = 0, 1, …`; the adversary's losses are
`loss t : Fin n → ℝ`. The cumulative loss of action `i` before round `t` is
`cumLoss loss t i = ∑_{s < t} loss s i`.

* *Follow the leader* (FTL) plays, in round `t`, a minimizer of `cumLoss loss t`: its
  minimization criterion uses only the losses of the rounds already observed. The predicate
  `IsFTL` allows any choice among tied actions; the rule `ftlTwo` also fixes how ties are broken.
* *Be the leader* (BTL) plays, in round `t`, a minimizer of `cumLoss loss (t + 1)`, which
  includes the loss of round `t` itself. It looks ahead and is not an online algorithm.

The regret of FTL is at most the sum over rounds of `loss t (a t) - loss t (a (t+1))`, the price
of the leader changing, and BTL suffers no more loss than the best fixed action in hindsight.
Both are the be-the-leader bound `Cslib.MachineLearning.FollowTheRegularizedLeader.be_the_leader`
with the zero regularizer, applied to the vertices `Pi.single i 1` of the simplex with the linear
losses `y ↦ ∑ᵢ loss t i * y i` (`isFTRLRun_single`).

The leader-change bound can be linear: on the bounded two-action sequence `(1/2, 0), (0, 1), (1, 0),
(0, 1), …` every FTL player, whatever its tie-breaking, loses `1` in every round after the first
while the best fixed action loses at most `T / 2`, so its external regret after `T` rounds is at
least `T / 2 - 1`.

*Fictitious play* in a matrix game is FTL for both players at once: each player best-responds to the
cumulative counterfactual payoffs of the rounds before the current one (the simultaneous recurrence
of Robinson's Definition 1 with zero initial scores), not to a profile that includes the opponent's
current move. A row is an FTL choice for the losses `-A i (col s)` exactly when it maximizes the
cumulative score of `MathlibExt.GameTheory.CumulativeBestResponse`.

## Main results

* `isFTRLRun_single`: FTL is an FTRL run with the zero regularizer on the simplex vertices.
* `IsFTL.regret_le_sum_leader_change`: FTL regret is at most the cost of leader changes.
* `IsBTL.algLoss_le`: the be-the-leader lemma.
* `isFTL_ftlTwo`: an explicit two-action FTL rule breaking ties towards action `0`.
* `IsFTL.adversarialLoss_regret_ge`: on `adversarialLoss`, every FTL player has external regret
  at least `T / 2 - 1` against action `1`; the losses lie in `[0, 1]`.
* `isFTL_smul_add_iff`: FTL is invariant under `loss t i ↦ c * loss t i + d t` with `c > 0`.
* `isFictitiousPlay_iff`: fictitious play is FTL for both players.
* `IsRowFPStep.isMaxOn_cumScore`: the row move of fictitious play is a cumulative-score leader;
  after at least one round it is hence a best response to the empirical distribution of past
  column moves (`IsRowFPStep.isBestResponse_empirical`).

## References

* A. Blum and Y. Mansour, *Learning, regret minimization, and equilibria*, in N. Nisan et al.
  (eds.), *Algorithmic Game Theory*, Cambridge University Press (2007), Chapter 4, §4.3.
* A. Kalai and S. Vempala, *Efficient algorithms for online decision problems*, J. Comput.
  System Sci. 71 (2005), 291–307, Lemma 3.1 (be the leader).
* J. Robinson, *An iterative method of solving a game*, Ann. of Math. (2) 54 (1951), 296–301,
  Definition 1.
-/

@[expose] public section

namespace Cslib.MachineLearning.FollowTheLeader

open Finset Matrix
open MathlibExt.GameTheory

/-! ### Cumulative losses and leaders -/

/-- The cumulative loss `∑_{s < t} loss s i` of action `i` before round `t`. -/
def cumLoss {n : ℕ} (loss : ℕ → Fin n → ℝ) (t : ℕ) (i : Fin n) : ℝ :=
  ∑ s ∈ range t, loss s i

/-- `a` follows the leader: in every round it plays a minimizer of the cumulative loss of the
rounds already observed. The predicate only constrains which actions are played; it does not
say how a tie is broken, so a tie may be broken using information that is not yet observed
(the explicit rule `ftlTwo` breaks ties in a fixed way). -/
def IsFTL {n : ℕ} (loss : ℕ → Fin n → ℝ) (a : ℕ → Fin n) : Prop :=
  ∀ t, IsMinOn (cumLoss loss t) Set.univ (a t)

/-- `b` is the leader: in every round it plays a minimizer of the cumulative loss including that
round. -/
def IsBTL {n : ℕ} (loss : ℕ → Fin n → ℝ) (b : ℕ → Fin n) : Prop :=
  ∀ t, IsMinOn (cumLoss loss (t + 1)) Set.univ (b t)

/-- An FTL choice has cumulative loss at most that of every action. -/
theorem IsFTL.le {n : ℕ} {loss : ℕ → Fin n → ℝ} {a : ℕ → Fin n} (ha : IsFTL loss a) (t : ℕ)
    (l : Fin n) : cumLoss loss t (a t) ≤ cumLoss loss t l :=
  isMinOn_univ_iff.1 (ha t) l

/-- A BTL choice has cumulative loss, including its round, at most that of every action. -/
theorem IsBTL.le {n : ℕ} {loss : ℕ → Fin n → ℝ} {b : ℕ → Fin n} (hb : IsBTL loss b) (t : ℕ)
    (l : Fin n) : cumLoss loss (t + 1) (b t) ≤ cumLoss loss (t + 1) l :=
  isMinOn_univ_iff.1 (hb t) l

/-- The loss `∑_{t < T} loss t (a t)` of the play `a` over the first `T` rounds. -/
def algLoss {n : ℕ} (loss : ℕ → Fin n → ℝ) (a : ℕ → Fin n) (T : ℕ) : ℝ :=
  ∑ t ∈ range T, loss t (a t)

/-- The external regret of the play `a` after `T` rounds against the fixed action `i`: the loss
it would have saved by playing `i` throughout. -/
def regret {n : ℕ} (loss : ℕ → Fin n → ℝ) (a : ℕ → Fin n) (T : ℕ) (i : Fin n) : ℝ :=
  algLoss loss a T - cumLoss loss T i

/-- One more round adds its loss to the cumulative loss. -/
theorem cumLoss_succ {n : ℕ} (loss : ℕ → Fin n → ℝ) (t : ℕ) (i : Fin n) :
    cumLoss loss (t + 1) i = cumLoss loss t i + loss t i :=
  sum_range_succ _ _

/-- One more round adds the loss of the action played in it. -/
theorem algLoss_succ {n : ℕ} (loss : ℕ → Fin n → ℝ) (a : ℕ → Fin n) (T : ℕ) :
    algLoss loss a (T + 1) = algLoss loss a T + loss T (a T) :=
  sum_range_succ _ _

/-- The next FTL choice is a be-the-leader choice for the current round. -/
theorem IsFTL.isBTL_succ {n : ℕ} {loss : ℕ → Fin n → ℝ} {a : ℕ → Fin n} (ha : IsFTL loss a) :
    IsBTL loss fun t => a (t + 1) :=
  fun t => ha (t + 1)

/-! ### FTL as follow the regularized leader on the simplex vertices -/

/-- The linear extension `y ↦ ∑ᵢ loss t i * y i` of the losses of round `t`. -/
def linLoss {n : ℕ} (loss : ℕ → Fin n → ℝ) (t : ℕ) (y : Fin n → ℝ) : ℝ :=
  ∑ i, loss t i * y i

/-- The linear loss at the vertex `Pi.single i 1` is the loss of action `i`. -/
theorem linLoss_single {n : ℕ} (loss : ℕ → Fin n → ℝ) (t : ℕ) (i : Fin n) :
    linLoss loss t (Pi.single i 1) = loss t i := by
  simp [linLoss, Pi.single_apply]

/-- With the zero regularizer, the FTRL objective at the vertex `Pi.single i 1` is the cumulative
loss of `i`. -/
theorem cumObj_zero_single {n : ℕ} (loss : ℕ → Fin n → ℝ) (t : ℕ) (i : Fin n) :
    FollowTheRegularizedLeader.cumObj 0 (linLoss loss) t (Pi.single i 1) = cumLoss loss t i := by
  simp [FollowTheRegularizedLeader.cumObj, cumLoss, linLoss_single]

/-- **FTL is FTRL without regularizer on the vertices.** -/
theorem isFTRLRun_single {n : ℕ} {loss : ℕ → Fin n → ℝ} {a : ℕ → Fin n} (ha : IsFTL loss a) :
    FollowTheRegularizedLeader.IsFTRLRun (Set.range fun i : Fin n => (Pi.single i 1 : Fin n → ℝ))
      0 (linLoss loss) fun t => Pi.single (a t) 1 := by
  refine fun t => ⟨⟨a t, rfl⟩, isMinOn_iff.2 ?_⟩
  rintro _ ⟨l, rfl⟩
  rw [cumObj_zero_single, cumObj_zero_single]
  exact ha.le t l

/-- **FTL regret is at most the cost of leader changes.** The regret of FTL against any fixed
action is at most `∑_{t < T} (loss t (a t) - loss t (a (t + 1)))`. This is
`FollowTheRegularizedLeader.be_the_leader` with the zero regularizer. -/
theorem IsFTL.regret_le_sum_leader_change {n : ℕ} {loss : ℕ → Fin n → ℝ} {a : ℕ → Fin n}
    (ha : IsFTL loss a) (T : ℕ) (i : Fin n) :
    regret loss a T i ≤ ∑ t ∈ range T, (loss t (a t) - loss t (a (t + 1))) := by
  have := FollowTheRegularizedLeader.be_the_leader (isFTRLRun_single ha) ⟨i, rfl⟩ T
  simp only [linLoss_single, Pi.zero_apply, sub_self, zero_add] at this
  rw [regret, algLoss, cumLoss, ← sum_sub_distrib]
  exact this

/-- **Be-the-leader lemma.** Playing in each round a leader of the losses including that round
loses no more than any fixed action. -/
theorem IsBTL.algLoss_le {n : ℕ} {loss : ℕ → Fin n → ℝ} {b : ℕ → Fin n} (hb : IsBTL loss b)
    (T : ℕ) (i : Fin n) : algLoss loss b T ≤ cumLoss loss T i := by
  let a : ℕ → Fin n := fun t => Nat.casesOn t i b
  have ha : IsFTL loss a := by
    intro t
    rw [isMinOn_univ_iff]
    intro l
    rcases t with _ | t
    · simp [cumLoss]
    · exact hb.le t l
  have := ha.regret_le_sum_leader_change T i
  rw [regret, algLoss, cumLoss, ← sum_sub_distrib] at this
  have h2 : ∑ t ∈ range T, (loss t (a t) - loss t i) =
      ∑ t ∈ range T, loss t (a t) - ∑ t ∈ range T, loss t i := sum_sub_distrib ..
  have h3 : ∑ t ∈ range T, (loss t (a t) - loss t (a (t + 1))) =
      ∑ t ∈ range T, loss t (a t) - ∑ t ∈ range T, loss t (b t) := sum_sub_distrib ..
  rw [algLoss, cumLoss]
  linarith

/-- If FTL never changes its leader, it has no positive regret. -/
theorem IsFTL.regret_nonpos_of_const {n : ℕ} {loss : ℕ → Fin n → ℝ} {a : ℕ → Fin n}
    (ha : IsFTL loss a) (hconst : ∀ t, a (t + 1) = a t) (T : ℕ) (i : Fin n) :
    regret loss a T i ≤ 0 := by
  simpa [hconst] using ha.regret_le_sum_leader_change T i

/-! ### Invariance under positive affine changes of the losses -/

/-- Minimizers over all actions are unchanged by a positive rescaling followed by adding a
constant. -/
theorem isMinOn_univ_smul_add_iff {n : ℕ} (v : Fin n → ℝ) (i : Fin n) {c : ℝ} (hc : 0 < c)
    (d : ℝ) : IsMinOn (fun l => c * v l + d) Set.univ i ↔ IsMinOn v Set.univ i := by
  simp only [isMinOn_univ_iff]
  refine forall_congr' fun l => ?_
  constructor
  · intro h
    exact le_of_mul_le_mul_left (by linarith) hc
  · intro h
    nlinarith

/-- FTL is unchanged when the losses are rescaled by a positive constant and shifted by a
round-dependent constant common to all actions. -/
theorem isFTL_smul_add_iff {n : ℕ} (loss : ℕ → Fin n → ℝ) (a : ℕ → Fin n) {c : ℝ} (hc : 0 < c)
    (d : ℕ → ℝ) : IsFTL (fun t i => c * loss t i + d t) a ↔ IsFTL loss a := by
  have h : ∀ t, cumLoss (fun t i => c * loss t i + d t) t =
      fun i => c * cumLoss loss t i + ∑ s ∈ range t, d s := fun t => by
    ext i
    simp [cumLoss, sum_add_distrib, mul_sum]
  refine forall_congr' fun t => ?_
  rw [h]
  exact isMinOn_univ_smul_add_iff _ _ hc _

/-! ### An explicit two-action FTL rule -/

/-- Two-action FTL breaking ties towards action `0`. -/
noncomputable def ftlTwo (loss : ℕ → Fin 2 → ℝ) (t : ℕ) : Fin 2 :=
  if cumLoss loss t 1 < cumLoss loss t 0 then 1 else 0

/-- The two-action rule `ftlTwo` follows the leader. -/
theorem isFTL_ftlTwo (loss : ℕ → Fin 2 → ℝ) : IsFTL loss (ftlTwo loss) := by
  intro t
  rw [isMinOn_univ_iff]
  intro l
  unfold ftlTwo
  split_ifs with h <;> fin_cases l <;> simp <;> linarith

/-! ### A bounded adversary with linear FTL regret -/

/-- The two-action losses `(1/2, 0), (0, 1), (1, 0), (0, 1), (1, 0), …`: `(1/2, 0)` in round `0`,
`(0, 1)` in the odd rounds and `(1, 0)` in the positive even rounds. -/
noncomputable def adversarialLoss (t : ℕ) : Fin 2 → ℝ :=
  if t = 0 then ![1 / 2, 0] else if t % 2 = 1 then ![0, 1] else ![1, 0]

/-- In round `0` the loss sequence `adversarialLoss` charges `(1/2, 0)`. -/
theorem adversarialLoss_zero : adversarialLoss 0 = ![1 / 2, 0] := rfl

/-- In the odd rounds the loss sequence `adversarialLoss` charges `(0, 1)`: loss `1` to action `1`
only. -/
theorem adversarialLoss_odd (k : ℕ) : adversarialLoss (2 * k + 1) = ![0, 1] := by
  have : (2 * k + 1) % 2 = 1 := by omega
  simp [adversarialLoss, this]

/-- In the positive even rounds the loss sequence `adversarialLoss` charges `(1, 0)`: loss `1` to
action `0` only. -/
theorem adversarialLoss_even (k : ℕ) : adversarialLoss (2 * k + 2) = ![1, 0] := by
  have : (2 * k + 2) % 2 = 0 := by omega
  simp [adversarialLoss, this]

/-- Every loss of the sequence `adversarialLoss` lies in `[0, 1]`. -/
theorem adversarialLoss_mem_Icc (t : ℕ) (i : Fin 2) : adversarialLoss t i ∈ Set.Icc 0 1 := by
  unfold adversarialLoss
  split_ifs <;> fin_cases i <;> norm_num

/-- **Cumulative losses of `adversarialLoss`.** For every `k`, the cumulative losses of actions
`0` and `1` before round `2 k + 1` are `k + 1/2` and `k`, and before round `2 k + 2` they are
`k + 1/2` and `k + 1`. -/
theorem cumLoss_adversarialLoss (k : ℕ) :
    (cumLoss adversarialLoss (2 * k + 1) 0 = k + 1 / 2 ∧
      cumLoss adversarialLoss (2 * k + 1) 1 = k) ∧
    (cumLoss adversarialLoss (2 * k + 2) 0 = k + 1 / 2 ∧
      cumLoss adversarialLoss (2 * k + 2) 1 = k + 1) := by
  have hodd : ∀ (k : ℕ) (i : Fin 2), cumLoss adversarialLoss (2 * k + 2) i =
      cumLoss adversarialLoss (2 * k + 1) i + ![0, 1] i := fun k i => by
    rw [cumLoss_succ, adversarialLoss_odd]
  have heven : ∀ (k : ℕ) (i : Fin 2), cumLoss adversarialLoss (2 * (k + 1) + 1) i =
      cumLoss adversarialLoss (2 * k + 2) i + ![1, 0] i := fun k i => by
    rw [show 2 * (k + 1) + 1 = 2 * k + 2 + 1 by ring, cumLoss_succ, adversarialLoss_even]
  have h1 : ∀ i : Fin 2, cumLoss adversarialLoss 1 i = ![1 / 2, 0] i := fun i => by
    simp [cumLoss, adversarialLoss_zero]
  induction k with
  | zero =>
    have h2 := hodd 0
    simp only [mul_zero, zero_add] at h2
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · simp [h1]
    · simp [h1]
    · rw [h2, h1]; simp
    · rw [h2, h1]; simp
  | succ k ih =>
    have e1 : cumLoss adversarialLoss (2 * (k + 1) + 1) 0 = (k + 1 : ℕ) + 1 / 2 := by
      rw [heven, ih.2.1]; simp; ring
    have e2 : cumLoss adversarialLoss (2 * (k + 1) + 1) 1 = (k + 1 : ℕ) := by
      rw [heven, ih.2.2]; simp
    refine ⟨⟨e1, e2⟩, ?_, ?_⟩
    · rw [hodd, e1]; simp
    · rw [hodd, e2]; simp

/-- On the two-action loss sequence `adversarialLoss` = `(1/2, 0), (0, 1), (1, 0), (0, 1), …`, every
FTL player plays action `1` at odd times and `0` at positive even times: the leaders after the first
round are strict, so tie-breaking is irrelevant. -/
theorem IsFTL.adversarialLoss_play {a : ℕ → Fin 2} (ha : IsFTL adversarialLoss a) (k : ℕ) :
    a (2 * k + 1) = 1 ∧ a (2 * k + 2) = 0 := by
  obtain ⟨⟨h0, h1⟩, h0', h1'⟩ := cumLoss_adversarialLoss k
  constructor
  · by_contra hne
    have ha0 : a (2 * k + 1) = 0 := by omega
    have := ha.le (2 * k + 1) 1
    rw [ha0, h0, h1] at this
    linarith
  · by_contra hne
    have ha1 : a (2 * k + 2) = 1 := by omega
    have := ha.le (2 * k + 2) 0
    rw [ha1, h0', h1'] at this
    linarith

/-- On the two-action loss sequence `adversarialLoss` = `(1/2, 0), (0, 1), (1, 0), (0, 1), …`, every
FTL player loses `1` in every round after the first. -/
theorem IsFTL.adversarialLoss_loss_eq_one {a : ℕ → Fin 2} (ha : IsFTL adversarialLoss a)
    {t : ℕ} (ht : 0 < t) : adversarialLoss t (a t) = 1 := by
  obtain ⟨k, rfl | rfl⟩ : ∃ k, t = 2 * k + 1 ∨ t = 2 * k + 2 := by
    rcases Nat.even_or_odd' t with ⟨k, rfl | rfl⟩
    · exact ⟨k - 1, Or.inr (by omega)⟩
    · exact ⟨k, Or.inl rfl⟩
  · rw [(ha.adversarialLoss_play k).1, adversarialLoss_odd]
    simp
  · rw [(ha.adversarialLoss_play k).2, adversarialLoss_even]
    simp

/-- On the two-action loss sequence `adversarialLoss` = `(1/2, 0), (0, 1), (1, 0), (0, 1), …`, every
FTL player loses at least `T - 1` in the first `T` rounds. -/
theorem IsFTL.adversarialLoss_algLoss_ge {a : ℕ → Fin 2} (ha : IsFTL adversarialLoss a)
    (T : ℕ) : (T : ℝ) - 1 ≤ algLoss adversarialLoss a T := by
  induction T with
  | zero => simp [algLoss]
  | succ T ih =>
    rw [algLoss_succ]
    rcases Nat.eq_zero_or_pos T with rfl | hT
    · simpa [algLoss] using (adversarialLoss_mem_Icc 0 (a 0)).1
    · rw [ha.adversarialLoss_loss_eq_one hT]
      push_cast
      linarith

/-- On the two-action loss sequence `adversarialLoss` = `(1/2, 0), (0, 1), (1, 0), (0, 1), …`, the
fixed action `1` loses at most `T / 2` in the first `T` rounds. -/
theorem cumLoss_adversarialLoss_one_le (T : ℕ) :
    cumLoss adversarialLoss T 1 ≤ (T : ℝ) / 2 := by
  rcases Nat.even_or_odd' T with ⟨k, rfl | rfl⟩
  · rcases k with _ | k
    · simp [cumLoss]
    · rw [show 2 * (k + 1) = 2 * k + 2 by ring, (cumLoss_adversarialLoss k).2.2]
      push_cast
      linarith
  · rw [(cumLoss_adversarialLoss k).1.2]
    push_cast
    linarith

/-- **FTL has linear regret against a bounded adversary.** On the two-action loss sequence
`adversarialLoss` = `(1/2, 0), (0, 1), (1, 0), (0, 1), …`, all in `[0, 1]`, every FTL player, with
any tie-breaking, has external regret at least `T / 2 - 1` after `T` rounds against the fixed action
`1`. -/
theorem IsFTL.adversarialLoss_regret_ge {a : ℕ → Fin 2} (ha : IsFTL adversarialLoss a) (T : ℕ) :
    (T : ℝ) / 2 - 1 ≤ regret adversarialLoss a T 1 := by
  have := ha.adversarialLoss_algLoss_ge T
  have := cumLoss_adversarialLoss_one_le T
  rw [regret]
  linarith

/-! ### Fictitious play as follow the leader -/

/-- The row move in round `t` of fictitious play in the matrix game `A` (row maximizes): it
maximizes the cumulative payoff against the column moves of the rounds before `t`. -/
def IsRowFPStep {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (row : ℕ → Fin m) (col : ℕ → Fin n)
    (t : ℕ) : Prop :=
  ∀ k, ∑ s ∈ range t, A k (col s) ≤ ∑ s ∈ range t, A (row t) (col s)

/-- The column move in round `t` of fictitious play (column minimizes): it minimizes the
cumulative payoff against the row moves of the rounds before `t`. -/
def IsColFPStep {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (row : ℕ → Fin m) (col : ℕ → Fin n)
    (t : ℕ) : Prop :=
  ∀ l, ∑ s ∈ range t, A (row s) (col t) ≤ ∑ s ∈ range t, A (row s) l

/-- A column move that also takes into account the row move of the same round. This lookahead
rule is not fictitious play. -/
def IsColLookaheadStep {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (row : ℕ → Fin m)
    (col : ℕ → Fin n) (t : ℕ) : Prop :=
  ∀ l, ∑ s ∈ range (t + 1), A (row s) (col t) ≤ ∑ s ∈ range (t + 1), A (row s) l

/-- **Simultaneous discrete fictitious play.** Both players best-respond, in every round, to the
cumulative payoffs of the previous rounds; ties are broken arbitrarily. -/
def IsFictitiousPlay {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (row : ℕ → Fin m)
    (col : ℕ → Fin n) : Prop :=
  ∀ t, IsRowFPStep A row col t ∧ IsColFPStep A row col t

/-- **Fictitious play is FTL for both players**, the row player with losses `-A i (col s)` and the
column player with losses `A (row s) j`. -/
theorem isFictitiousPlay_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (row : ℕ → Fin m)
    (col : ℕ → Fin n) :
    IsFictitiousPlay A row col ↔
      IsFTL (fun s i => -A i (col s)) row ∧ IsFTL (fun s j => A (row s) j) col := by
  simp only [IsFictitiousPlay, IsFTL, isMinOn_univ_iff, cumLoss, IsRowFPStep, IsColFPStep,
    sum_neg_distrib, neg_le_neg_iff, forall_and]

/-- The row move of fictitious play maximizes the cumulative score of the column history. -/
theorem IsRowFPStep.isMaxOn_cumScore {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {row : ℕ → Fin m} {col : ℕ → Fin n} {t : ℕ} (h : IsRowFPStep A row col t) :
    IsMaxOn (CumulativeBestResponse.cumScore A fun s : Fin t => col s) Set.univ (row t) := by
  rw [isMaxOn_univ_iff]
  intro k
  simp only [CumulativeBestResponse.cumScore]
  rw [Fin.sum_univ_eq_sum_range (fun s => A k (col s)),
    Fin.sum_univ_eq_sum_range (fun s => A (row t) (col s))]
  exact h k

/-- After at least one round, the row move of fictitious play is a best response, against every
mixed row strategy, to the empirical distribution of the past column moves. -/
theorem IsRowFPStep.isBestResponse_empirical {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {row : ℕ → Fin m} {col : ℕ → Fin n} {t : ℕ} (h : IsRowFPStep A row col t) (ht : 0 < t)
    (p : Convexity.StdSimplex ℝ (Fin m)) :
    p.weights ⬝ᵥ (A *ᵥ (CumulativeBestResponse.empiricalStrategy ht fun s : Fin t => col s).weights)
      ≤ (Convexity.StdSimplex.single (R := ℝ) (row t)).weights ⬝ᵥ
        (A *ᵥ (CumulativeBestResponse.empiricalStrategy ht fun s : Fin t => col s).weights) :=
  (CumulativeBestResponse.isBestResponse_empirical_iff_isMaxOn_cumScore ht A _ _).2
    h.isMaxOn_cumScore p

end Cslib.MachineLearning.FollowTheLeader

end
