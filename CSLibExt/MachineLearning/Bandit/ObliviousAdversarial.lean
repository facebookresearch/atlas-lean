/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.ProbabilityMassFunction.Expectation
public import Mathlib.Data.Fin.Tuple.Take

/-!
# Oblivious adversarial bandits

In a `k`-armed oblivious adversarial bandit with horizon `n`, an adversary fixes a reward table
`x = (x_{t,i})`, the reward `x_{t,i}` of arm `i` in round `t`, before play begins. In each round a
randomized policy chooses an arm from its past choices and the rewards it observed, and then
observes only the reward of the arm it chose. The regret of the policy `π` on the table `x` is

  `R_n(π, x) = max_i ∑_t x_{t,i} - 𝔼[∑_t x_{t,A_t}]`,

the expectation being over the policy's internal randomization (Lattimore and Szepesvári,
Section 11.1).

## Main definitions

* `Policy k`: for each round and each history of the earlier arms and observed rewards, a
  probability mass function on the arms.
* `history x a`: the history `(a_1, x_{1,a_1}, …, a_n, x_{n,a_n})` of playing the arms `a` on
  the table `x`.
* `actionLaw π x`: the law of the arms `(A_1, …, A_n)` chosen when `π` plays on `x`, a
  probability mass function on `Fin n → Fin k`, built by drawing one arm after the other.
* `regret π x`: the regret `R_n(π, x)`, with the expectation `PMF.expect` under `actionLaw π x`.

`expect_actionLaw_succ` computes the expectation of a real function of the arms under the action
law of `n + 1` rounds from the action law of `n` rounds.

## Main statements

* `actionLaw_eq_prod`, the product formula: the mass of an arm sequence `a` under the action law
  is `∏_{t ≤ n} π_t(a_t | a_1, x_{1,a_1}, …, a_{t-1}, x_{t-1,a_{t-1}})`, so these products sum to
  `1`, and the marginal of the action law on the first `m` arms is the action law of the first `m`
  rounds of the table, whose masses are the same products over `t ≤ m`. Its parts are
  `actionLaw_apply` and `map_take_actionLaw`, proved by induction on the horizon from the
  recursive definition of `actionLaw`.

## Conventions

Arms and rounds are counted from `0`: the arm `i ∈ {1, …, k}` of the source is stored as
`i - 1`, the round `t ∈ {1, …, n}` as `t - 1`, so the source's `x_{t,i}` is `x (t - 1) (i - 1)`
for a table `x : Fin n → Fin k → ℝ`, and the policy's distribution `π t h` at a history `h` of
`t` rounds is the source's `π_{t+1}(· | h)`. A policy is a sequence over all rounds, so the same
policy runs for every horizon; the horizon `n = 0` is allowed.

The source takes the rewards in `[0, 1]`. Here a reward table is any real table
`Fin n → Fin k → ℝ`: the definitions make sense for every such table, and results that need the
range `[0, 1]` take it as a hypothesis. The policy needs no measurability: on a fixed table, only
the finitely many histories `history x a` occur. The regret is not always nonnegative: an
adaptive policy can collect more reward than every fixed arm on a given table. On the two-armed
table whose rewards are `(1, 0)` in the first round and `(0, 1)` in the second, each arm collects
`1`, while the policy that plays the first arm and then switches to the second after observing the
reward `1` collects `2`: its regret is `-1`.

## References

* T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020,
  Section 11.1 (adversarial bandits, policies and the regret (11.1)), the display at the start of
  Section 11.2 (the conditional law of the arm played in round `t` given the history), Section
  11.5, Notes 4 (oblivious adversaries) and 12 (no measurability condition on the policy), and
  Theorem 3.3 (Ionescu–Tulcea: the law of the first `n` coordinates is the product of the
  kernels).
-/

@[expose] public section

open Finset

namespace Cslib.MachineLearning.Bandit.Adversarial

/-- **Policy for an oblivious adversarial bandit** (Lattimore and Szepesvári, Section 11.1). A
policy for `k` arms gives, for each round `t` and each history `h : Fin t → Fin k × ℝ` of the `t`
earlier rounds, the pairs `(a_s, r_s)` of the arm chosen and the reward observed, a probability
mass function `π t h` on the arms: the law of the arm chosen next. The sequence runs over all
rounds, so the same policy serves every horizon. No measurability is required: on a fixed reward
table only finitely many histories occur. Rounds and arms are counted from `0`, the arm
`i ∈ {1, …, k}` being stored as `i - 1`: `π t h` is the source's `π_{t+1}(· | h)`, which reads a
history of `t` rounds. -/
abbrev Policy (k : ℕ) : Type := (t : ℕ) → (Fin t → Fin k × ℝ) → PMF (Fin k)

variable {k n : ℕ}

/-- **History of play on a reward table.** The history of playing the arms `a = (a_1, …, a_n)` on
the reward table `x = (x_{t,i})` is the sequence of pairs `(a_s, x_{s,a_s})` of the arm chosen and
the reward observed in each round `s`: a policy that chooses these arms on `x` observes exactly
this history. Rounds and arms are counted from `0`: the coordinate `s` holds round `s + 1`. -/
def history (x : Fin n → Fin k → ℝ) (a : Fin n → Fin k) : Fin n → Fin k × ℝ :=
  fun s ↦ (a s, x s (a s))

@[simp]
theorem history_apply (x : Fin n → Fin k → ℝ) (a : Fin n → Fin k) (s : Fin n) :
    history x a s = (a s, x s (a s)) := rfl

/-- **Action law of a policy on a reward table.** Fix `k` arms, a horizon `n`, a real reward table
`x = (x_{t,i})` and a policy `π`. The action law is the law of the arms `(A_1, …, A_n)` that `π`
chooses when it plays on `x`: `A_1` has law `π_1(· | ∅)`, and given `A_1, …, A_t`, the arm
`A_{t+1}` has law `π_{t+1}(· | A_1, x_{1,A_1}, …, A_t, x_{t,A_t})`. It is defined by recursion
on `n`: the action law of `n + 1` rounds draws the first `n` arms from the action law of `n`
rounds, then an arm from `π_{n+1}` at the history they produce, and appends it. For `n = 0` it is
the point mass at the empty sequence. Rounds and arms are counted from `0`: the coordinate `t` of
the arm sequence is `A_{t+1} - 1`. -/
noncomputable def actionLaw (π : Policy k) :
    {n : ℕ} → (Fin n → Fin k → ℝ) → PMF (Fin n → Fin k)
  | 0, _ => PMF.pure default
  | n + 1, x => (actionLaw π (Fin.init x)).bind fun a ↦
      (π n (history (Fin.init x) a)).map fun i ↦ (Fin.snoc a i : Fin (n + 1) → Fin k)

@[simp]
theorem actionLaw_zero (π : Policy k) (x : Fin 0 → Fin k → ℝ) :
    actionLaw π x = PMF.pure default := rfl

theorem actionLaw_succ (π : Policy k) (x : Fin (n + 1) → Fin k → ℝ) :
    actionLaw π x = (actionLaw π (Fin.init x)).bind fun a ↦
      (π n (history (Fin.init x) a)).map fun i ↦ (Fin.snoc a i : Fin (n + 1) → Fin k) := rfl

/- On finite measurable spaces with measurable singletons, the expectation of a real-valued
function under `p.bind f` is the expectation under `p` of its expectations under the `f a`. -/
private theorem expect_bind {α β : Type*} [Finite α] [Finite β] [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace β] [MeasurableSingletonClass β]
    (p : PMF α) (f : α → PMF β) (g : β → ℝ) :
    (p.bind f).expect g = p.expect fun a ↦ (f a).expect g := by
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  simp_rw [PMF.expect_eq_sum, PMF.bind_apply, tsum_fintype, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [ENNReal.toReal_sum fun a _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
    (PMF.apply_ne_top _ _), Finset.sum_mul]
  exact Finset.sum_congr rfl fun a _ ↦ by rw [ENNReal.toReal_mul, mul_assoc]

/- For a real-valued function `f` of the arms of `n + 1` rounds, its expectation under the action
law is the expectation, under the action law of the first `n` rounds, of its expectation over the
arm of the last round. -/
theorem expect_actionLaw_succ (π : Policy k) (x : Fin (n + 1) → Fin k → ℝ)
    (f : (Fin (n + 1) → Fin k) → ℝ) :
    (actionLaw π x).expect f = (actionLaw π (Fin.init x)).expect fun a ↦
      (π n (history (Fin.init x) a)).expect fun i ↦ f (Fin.snoc a i) := by
  rw [actionLaw_succ, expect_bind]
  simp_rw [PMF.expect_map]
  rfl

/-- **Regret in an oblivious adversarial bandit** (Lattimore and Szepesvári, Section 11.1). Fix
`k ≥ 1` arms, a horizon `n`, a reward table `x = (x_{t,i})` fixed in advance by the adversary and
a policy `π`. The regret of `π` on `x` is
`R_n(π, x) = max_i ∑_t x_{t,i} - 𝔼[∑_t x_{t,A_t}]`,
where `(A_1, …, A_n)` has the action law of `π` on `x` (`actionLaw π x`) and the expectation is
the expectation under that probability mass function (`PMF.expect`). The source takes
`x ∈ [0, 1]^{n × k}`; the definition applies to every real table, and results that need the
range take it as a hypothesis. The regret can be negative: an adaptive policy can collect more
reward than every fixed arm. Rounds and arms are counted from `0`: the source's `x_{t,i}` is
`x (t - 1) (i - 1)`. -/
noncomputable def regret [NeZero k] (π : Policy k) (x : Fin n → Fin k → ℝ) : ℝ :=
  univ.sup' univ_nonempty (fun i ↦ ∑ t, x t i) - (actionLaw π x).expect fun a ↦ ∑ t, x t (a t)

/-! ### The product formula -/

/- The image of `p` under appending an arm to `b` gives an arm sequence `a` the mass of its last arm
when its first arms are `b`, and `0` otherwise. -/
private theorem map_snoc_apply (p : PMF (Fin k)) (b : Fin n → Fin k) (a : Fin (n + 1) → Fin k) :
    (p.map fun i ↦ (Fin.snoc b i : Fin (n + 1) → Fin k)) a =
      if Fin.init a = b then p (a (Fin.last n)) else 0 := by
  rw [PMF.map_apply]
  split_ifs with h
  · rw [tsum_eq_single (a (Fin.last n))]
    · rw [ite_eq_left (by rw [← h, Fin.snoc_init_self])]
    · intro i hi
      exact ite_eq_right fun ha ↦ hi (by rw [ha, Fin.snoc_last])
  · exact tsum_eq_zero_iff.2 fun i ↦ ite_eq_right fun ha ↦ h (by rw [ha, Fin.init_snoc])

/- The mass of an arm sequence under the action law is the product, over the rounds, of the
probability that the policy gives its arm at the history of the earlier rounds. -/
theorem actionLaw_apply (π : Policy k) :
    ∀ {n : ℕ} (x : Fin n → Fin k → ℝ) (a : Fin n → Fin k),
      actionLaw π x a = ∏ t : Fin n, π t (Fin.take t t.isLt.le (history x a)) (a t)
  | 0, x, a => by
    rw [actionLaw_zero, Fin.prod_univ_zero, Subsingleton.elim a default, PMF.pure_apply_self]
  | n + 1, x, a => by
    rw [actionLaw_succ, PMF.bind_apply, tsum_eq_single (Fin.init a), map_snoc_apply,
      ite_eq_left rfl, actionLaw_apply π (Fin.init x) (Fin.init a), Fin.prod_univ_castSucc]
    · rfl
    · intro b hb
      rw [map_snoc_apply, ite_eq_right (Ne.symm hb), mul_zero]

/- Forgetting the last arm maps the action law of `n + 1` rounds to the action law of the first `n`
rounds. -/
private theorem map_init_actionLaw (π : Policy k) (x : Fin (n + 1) → Fin k → ℝ) :
    (actionLaw π x).map Fin.init = actionLaw π (Fin.init x) := by
  rw [actionLaw_succ, PMF.map_bind]
  simp_rw [PMF.map_comp]
  have h (b : Fin n → Fin k) :
      (Fin.init ∘ fun i ↦ (Fin.snoc b i : Fin (n + 1) → Fin k)) = Function.const (Fin k) b := by
    funext i
    simp
  simp_rw [h, PMF.map_const]
  exact PMF.bind_pure _

/- The marginal of the action law on the first `m` arms is the action law of the first `m` rounds
of the table. -/
theorem map_take_actionLaw (π : Policy k) :
    ∀ {n : ℕ} (x : Fin n → Fin k → ℝ) (m : ℕ) (hm : m ≤ n),
      (actionLaw π x).map (Fin.take m hm) = actionLaw π (Fin.take m hm x)
  | 0, x, m, hm => by
    obtain rfl : m = 0 := Nat.le_zero.1 hm
    rw [actionLaw_zero, actionLaw_zero, PMF.pure_map]
    exact congrArg PMF.pure (Subsingleton.elim _ _)
  | n + 1, x, m, hm => by
    rcases Nat.lt_or_eq_of_le hm with h | rfl
    · have hmn : m ≤ n := Nat.lt_succ_iff.1 h
      have htake : (Fin.take m hm : (Fin (n + 1) → Fin k) → Fin m → Fin k) =
          Fin.take m hmn ∘ Fin.init := rfl
      rw [htake, ← PMF.map_comp, map_init_actionLaw, map_take_actionLaw π (Fin.init x) m hmn,
        Fin.take_init]
    · have hid : (Fin.take (n + 1) hm : (Fin (n + 1) → Fin k) → Fin (n + 1) → Fin k) = id :=
        funext fun v ↦ Fin.take_eq_self v
      rw [hid, PMF.map_id, Fin.take_eq_self]

/-- **Product formula for the action law.** Fix `k` arms, a horizon `n`, a real reward table
`x = (x_{t,i})` and a policy `π`, with no measurability condition. For an arm sequence
`a = (a_1, …, a_n)`, let
`p_{π,x}(a) = ∏_{t ≤ n} π_t(a_t | a_1, x_{1,a_1}, …, a_{t-1}, x_{t-1,a_{t-1}})`.
Then:
* `p_{π,x}` is the action law of `π` on `x` (`actionLaw π x`), as a function to `[0, ∞]`;
* in particular it is a probability distribution on the arm sequences: its values sum to `1`;
* for every `m ≤ n`, the marginal of the action law on the first `m` arms is the action law of `π`
  on the first `m` rounds of `x`, and it gives `(a_1, …, a_m)` the same product taken over
  `t ≤ m`.

Rounds and arms are counted from `0`: the factor of round `t + 1` is `π t` at the history of the
first `t` rounds, `Fin.take t _ (history x a)`, evaluated at the arm `a t`. -/
theorem actionLaw_eq_prod (π : Policy k) (x : Fin n → Fin k → ℝ) :
    (⇑(actionLaw π x) = fun a ↦ ∏ t : Fin n, π t (Fin.take t t.isLt.le (history x a)) (a t)) ∧
    ∑ a : Fin n → Fin k, ∏ t : Fin n, π t (Fin.take t t.isLt.le (history x a)) (a t) = 1 ∧
    ∀ (m : ℕ) (hm : m ≤ n),
      (actionLaw π x).map (Fin.take m hm) = actionLaw π (Fin.take m hm x) ∧
      ∀ b : Fin m → Fin k, (actionLaw π x).map (Fin.take m hm) b =
        ∏ t : Fin m, π t (Fin.take t t.isLt.le (history (Fin.take m hm x) b)) (b t) := by
  refine ⟨funext (actionLaw_apply π x), ?_, fun m hm ↦ ⟨map_take_actionLaw π x m hm, fun b ↦ ?_⟩⟩
  · rw [← (actionLaw π x).tsum_coe, tsum_fintype]
    exact Finset.sum_congr rfl fun a _ ↦ (actionLaw_apply π x a).symm
  · rw [map_take_actionLaw, actionLaw_apply]

end Cslib.MachineLearning.Bandit.Adversarial
