/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.GameTheory.ConcurrentLimitAverage
public import CSLibExt.GameTheory.ConcurrentTerminalReward
import CSLibExt.Computability.Games.MeanPayoffDeterminacy

/-!
# Equilibrium payoffs in concurrent limit-average games

We use the concurrent game with observable actions, its behavioral strategies and its induced
play law. Transitions in this model are deterministic *given the joint action*; the law is
stochastic because players randomize independently. Stationarity restricts a player's memory,
not the deviations against which an equilibrium is tested. Expected stage rewards and the
expectation of the pathwise lower mean are different objects; we do not interchange expectation
and a limit. The upper mean is a comparison criterion, not the objective in the Nash problem.

## References

* M. Ummels and D. Wojtczak, *The complexity of Nash equilibria in limit-average games*,
  CONCUR 2011, pp. 482–496, doi:10.1007/978-3-642-23217-6_32. Section and page references
  below use the open version <https://arxiv.org/abs/1109.6220v1>.
-/

@[expose] public section

namespace Cslib.ConcurrentLimitAverageWanted

open MeasureTheory
open scoped ENNReal NNReal
open Cslib.Automata.MeanPayoff (Mode)

universe u

/-- The stochastic arena underlying a concurrent game has the same legal actions and puts
unit mass on the deterministic successor of each state and joint action. No observation or
strategy space is changed by this arena-level construction.

Sources: [Ummels and Wojtczak](https://arxiv.org/abs/1109.6220v1), §2, p. 4 (concurrent games);
the Dirac embedding is derived here. -/
noncomputable def ConcurrentGame.toStochasticArena {I S A : Type u}
    (G : ConcurrentGame I S A) :
    Cslib.GameTheory.ConcurrentTerminalReward.Arena S I A :=
  Cslib.GameTheory.ConcurrentTerminalReward.deterministicArena (fun i s => ↑(G.actions i s))
    (fun i s => G.actions_nonempty i s) G.trans

/-- A randomized strategy is stationary when its distribution after every history is the same
as after the empty past with the same last state. It need not be pure.

Sources: [Ummels and Wojtczak](https://arxiv.org/abs/1109.6220v1), §2, p. 5 (singleton memory and
stationary strategies). -/
def Strategy.IsStationary {I S A : Type u}
    [Fintype A] {G : ConcurrentGame I S A} {i : I}
    (σ : Strategy I S A G i) : Prop :=
  ∀ h : History I S A, σ.prob h = σ.prob ([], h.2)

/-- The upper limit-average reward is the limsup of the arithmetic means of the first `n + 1`
state rewards, in the extended reals. The paper's payoff uses the lower mean instead.

Sources: [Ummels and Wojtczak](https://arxiv.org/abs/1109.6220v1), §2, p. 4 (lower mean); the
upper companion is defined here. -/
noncomputable def upperLimitAveragePayoff {I S A : Type u}
    (G : ConcurrentGame I S A) (i : I) (s : ℕ → S) : EReal :=
  Mode.eval .limSupAvg fun n => (G.reward i (s n) : ℝ)

/-- The pathwise lower limit-average payoff is at most the upper one, even when the averages
do not converge.

Sources: derived here from the limit-average criterion of [Ummels and
Wojtczak](https://arxiv.org/abs/1109.6220v1), §2, p. 4. -/
theorem limitAveragePayoff_le_upper {I S A : Type u}
    (G : ConcurrentGame I S A) (i : I) (s : ℕ → S) :
    limitAveragePayoff G i s ≤ upperLimitAveragePayoff G i s := by
  rw [limitAveragePayoff_eq]
  exact Cslib.Games.meanPayoffInf_le_meanPayoffSup _

/-- Once a legal play reaches a terminal state at time `k`, its lower limit-average payoff
is that state's reward, regardless of the rewards in the finite prefix.

Sources: [Ummels and Wojtczak](https://arxiv.org/abs/1109.6220v1), §2, p. 5 (prefix independence
and terminal rewards). -/
theorem limitAveragePayoff_of_terminal {I S A : Type u}
    (G : ConcurrentGame I S A) (i : I) {s : ℕ → S} {a : ℕ → I → A}
    (hplay : IsPlay G s a) (k : ℕ) (ht : IsTerminal G (s k)) :
    limitAveragePayoff G i s = ((G.reward i (s k) : ℝ) : EReal) := by
  have htail (n : ℕ) : s (n + k) = s k := by
    induction n with
    | zero => simp
    | succ n ih =>
      obtain ⟨ha, hstep⟩ := hplay (n + k)
      rw [Nat.succ_add, ← hstep, ih]
      exact ht _ (ih ▸ ha)
  rw [limitAveragePayoff_eq, ← Cslib.Games.meanPayoffInf_shift _ k]
  simp_rw [htail]
  exact Cslib.Games.meanPayoffInf_const _

/-- In a terminal-reward game, the lower limit-average reward is zero on a state sequence
that never visits a terminal state: every individual reward is zero.

Sources: [Ummels and Wojtczak](https://arxiv.org/abs/1109.6220v1), §2, p. 5 (terminal-reward
games). -/
theorem limitAveragePayoff_of_no_terminal {I S A : Type u}
    (G : ConcurrentGame I S A) (hG : IsTerminalReward G) (i : I) (s : ℕ → S)
    (h : ∀ n, ¬ IsTerminal G (s n)) : limitAveragePayoff G i s = 0 := by
  have hz (n : ℕ) : G.reward i (s n) = 0 := by
    by_contra hn
    exact h n (hG i _ hn)
  rw [limitAveragePayoff_eq]
  simp only [hz, Rat.cast_zero]
  simpa using Cslib.Games.meanPayoffInf_const 0

/-- The weight of one successor step factors as the independent players' action probabilities
times the transition probability of the stochastic arena for that joint action.

Sources: [Ummels and Wojtczak](https://arxiv.org/abs/1109.6220v1), §2, pp. 5–6 (conditional
probability of an action profile); the Dirac factorization is derived here. -/
theorem stepWeight_eq_prod_mul_transition {I S A : Type u}
    [Fintype I] [Fintype A] [DecidableEq S]
    (G : ConcurrentGame I S A) (σ : ∀ i, Strategy I S A G i) {n : ℕ}
    (x : Π j : Finset.Iic n, StepSpace I S A j) (a : I → A) (t : S) :
    stepWeight G σ x (a, t) = (∏ i, ENNReal.ofReal ((σ i).prob (histOf x) (a i))) *
      (G.toStochasticArena.tab (pastState x n le_rfl) a) t := by
  classical
  by_cases h : t = G.trans (pastState x n le_rfl) a <;>
    simp [stepWeight, ConcurrentGame.toStochasticArena,
      Cslib.GameTheory.ConcurrentTerminalReward.deterministicArena, PMF.pure_apply, h]

/-- The expected stage reward at time `n` is the integral of the reward of the `n`th state,
not an average of previous rewards and not the expected limit-average payoff.

Sources: derived here by applying the expectation of [Ummels and
Wojtczak](https://arxiv.org/abs/1109.6220v1), §2, p. 6, to the state reward at time `n`. -/
noncomputable def expectedStageReward {I S A : Type u}
    [Fintype I] [Fintype S] [Fintype A] [DecidableEq I] [DecidableEq S]
    [Nonempty I] [Nonempty S] (G : ConcurrentGame I S A)
    (σ : ∀ i, Strategy I S A G i) (s₀ : S) (i : I)
    (n : ℕ) : ℝ :=
  ∫ x, (G.reward i (trajStates x n) : ℝ) ∂inducedMeasure G σ s₀

/-- At time zero the expected stage reward is the reward of the specified initial state.

Sources: derived here from the induced play law in [Ummels and
Wojtczak](https://arxiv.org/abs/1109.6220v1), §2, pp. 5–6. -/
@[simp] theorem expectedStageReward_zero {I S A : Type u}
    [Fintype I] [Fintype S] [Fintype A] [DecidableEq I] [DecidableEq S]
    [Nonempty I] [Nonempty S] (G : ConcurrentGame I S A)
    (σ : ∀ i, Strategy I S A G i) (s₀ : S) (i : I) :
    expectedStageReward G σ s₀ i 0 = G.reward i s₀ := by
  unfold expectedStageReward
  calc
    _ = ∫ _x, (G.reward i s₀ : ℝ) ∂inducedMeasure G σ s₀ :=
      integral_congr_ae ((ae_play_of_inducedMeasure G σ s₀).mono fun x hx => by rw [hx.1])
    _ = _ := by simp

/-- If the state at time `k` is almost surely terminal, then the expected limit-average
payoff equals the expected reward at that time. Different plays may enter different sinks.

Sources: derived here from the pathwise terminal reward and induced expectation in [Ummels and
Wojtczak](https://arxiv.org/abs/1109.6220v1), §2, pp. 5–6. -/
theorem expectedPayoff_eq_expectedStageReward_of_ae_terminal {I S A : Type u}
    [Fintype I] [Fintype S] [Fintype A] [DecidableEq I] [DecidableEq S]
    [Nonempty I] [Nonempty S] (G : ConcurrentGame I S A) (σ : ∀ i, Strategy I S A G i)
    (s₀ : S) (i : I) (k : ℕ)
    (ht : ∀ᵐ x ∂inducedMeasure G σ s₀, IsTerminal G (trajStates x k)) :
    expectedPayoff G σ s₀ i = expectedStageReward G σ s₀ i k := by
  apply integral_congr_ae
  filter_upwards [ae_play_of_inducedMeasure G σ s₀, ht] with x hx hterm
  rw [limitAveragePayoff_of_terminal G i hx.2.1 k hterm, EReal.toReal_coe]

/-- With a terminal initial state the expected limit-average payoff is its reward under every
profile, including randomized history-dependent profiles.

Sources: derived here from the terminal-state and expectation formulas of [Ummels and
Wojtczak](https://arxiv.org/abs/1109.6220v1), §2, pp. 5–6. -/
theorem expectedPayoff_of_terminal {I S A : Type u}
    [Fintype I] [Fintype S] [Fintype A] [DecidableEq I] [DecidableEq S]
    [Nonempty I] [Nonempty S] (G : ConcurrentGame I S A) (σ : ∀ i, Strategy I S A G i) {s₀ : S}
    (ht : IsTerminal G s₀) (i : I) : expectedPayoff G σ s₀ i = G.reward i s₀ := by
  rw [expectedPayoff_eq_expectedStageReward_of_ae_terminal G σ s₀ i 0
    ((ae_play_of_inducedMeasure G σ s₀).mono fun _ hx => hx.1.symm ▸ ht), expectedStageReward_zero]

/-- A profile is an additive `ε`-Nash equilibrium for the lower mean payoff if every player
can gain at most the nonnegative tolerance `ε` by changing only that player's whole strategy.
Deviations may randomize and may use the entire observed history.

Sources: [Ummels and Wojtczak](https://arxiv.org/abs/1109.6220v1), §1, p. 3 (ε-equilibrium), §3,
p. 7 (unilateral deviation); the gain condition is used here for any finite nonempty player set.
-/
def IsEpsilonNash {I S A : Type u}
    [Fintype I] [Fintype S] [Fintype A] [DecidableEq I] [DecidableEq S]
    [Nonempty I] [Nonempty S] (G : ConcurrentGame I S A)
    (ε : ℝ≥0) (σ : ∀ i, Strategy I S A G i) (s₀ : S) : Prop :=
  ∀ i (τ : Strategy I S A G i),
    expectedPayoff G (Function.update σ i τ) s₀ i ≤ expectedPayoff G σ s₀ i + ε

/-- At zero tolerance, the additive deviation inequalities characterize exact Nash equilibrium.

Sources: derived here from [Ummels and Wojtczak](https://arxiv.org/abs/1109.6220v1), §1, p. 3 and
§3, p. 7. -/
@[simp] theorem isEpsilonNash_zero_iff {I S A : Type u}
    [Fintype I] [Fintype S] [Fintype A] [DecidableEq I] [DecidableEq S]
    [Nonempty I] [Nonempty S] (G : ConcurrentGame I S A) (σ : ∀ i, Strategy I S A G i) (s₀ : S) :
    IsEpsilonNash G 0 σ s₀ ↔ IsNashEquilibrium G σ s₀ := by
  simp only [IsEpsilonNash, IsNashEquilibrium, NNReal.coe_zero, add_zero, EReal.coe_le_coe_iff]

/-- Increasing the tolerance preserves an approximate equilibrium for the same initial state.

Sources: derived here from the additive gain bound in [Ummels and
Wojtczak](https://arxiv.org/abs/1109.6220v1), §1, p. 3. -/
theorem IsEpsilonNash.mono {I S A : Type u}
    [Fintype I] [Fintype S] [Fintype A] [DecidableEq I] [DecidableEq S]
    [Nonempty I] [Nonempty S] (G : ConcurrentGame I S A)
    {ε δ : ℝ≥0} {σ : ∀ i, Strategy I S A G i} {s₀ : S}
    (h : IsEpsilonNash G ε σ s₀) (hle : ε ≤ δ) : IsEpsilonNash G δ σ s₀ :=
  fun i τ => (h i τ).trans (add_le_add le_rfl (show (ε : ℝ) ≤ (δ : ℝ) from hle))

/-- The attainable Nash payoff vectors from `s₀` are exactly the real vectors of expected
pathwise lower mean rewards of single profiles with no profitable unilateral deviation.
All coordinates must come from the same profile.

Sources: [Ummels and Wojtczak](https://arxiv.org/abs/1109.6220v1), §2, p. 6 (expected payoff
vector) and §3, pp. 7–8 (Nash and NE); the set of attainable vectors is collected here. -/
def nashPayoffVectors {I S A : Type u}
    [Fintype I] [Fintype S] [Fintype A] [DecidableEq I] [DecidableEq S]
    [Nonempty I] [Nonempty S] (G : ConcurrentGame I S A) (s₀ : S) : Set (I → ℝ) :=
  {p | ∃ σ : ∀ i, Strategy I S A G i, IsNashEquilibrium G σ s₀ ∧ expectedPayoff G σ s₀ = p}

/-- The NE decision predicate holds exactly when one attainable Nash payoff vector lies
coordinatewise between the given extended-rational bounds, with both endpoints included.

Sources: [Ummels and Wojtczak](https://arxiv.org/abs/1109.6220v1), §3, p. 8 (the decision problem
NE); equivalence derived here. -/
theorem hasNEBetween_iff_exists_payoffVector {I S A : Type u}
    [Fintype I] [Fintype S] [Fintype A] [DecidableEq I] [DecidableEq S]
    [Nonempty I] [Nonempty S] (G : ConcurrentGame I S A)
    (s₀ : S) (lo hi : I → WithBot (WithTop ℚ)) :
    HasNEBetween G s₀ lo hi ↔ ∃ p ∈ nashPayoffVectors G s₀, ∀ i,
      thresholdToEReal (lo i) ≤ (p i : EReal) ∧ (p i : EReal) ≤ thresholdToEReal (hi i) := by
  constructor
  · rintro ⟨σ, hσ, hb⟩
    exact ⟨_, ⟨σ, hσ, rfl⟩, hb⟩
  · rintro ⟨_, ⟨σ, hσ, rfl⟩, hb⟩
    exact ⟨σ, hσ, hb⟩

end Cslib.ConcurrentLimitAverageWanted
