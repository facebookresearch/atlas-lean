/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.ProductMeasure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Instances.Matrix

/-!
# Seeded policies for stochastic linear bandits

In a stochastic linear bandit with parameter `θ ∈ ℝ^d`, the reward of the action `a ∈ ℝ^d` played
at round `t` is `⟨θ, a⟩ + η_t`, where the noises `η_1, η_2, …` are independent, of laws
`N_1, N_2, …`, and independent of the policy's internal randomness. A seeded policy on an action
set `𝒜 ⊆ ℝ^d` draws its internal randomness, a seed, once, and then plays at each round an action
of `𝒜` that is a measurable function of the seed and of the history of the earlier rounds. Given
the seed and the noise sequence, the history is determined (`run`). The policy is `ρ`-replicable
at horizon `n` (`SeededPolicy.IsReplicable`) when two executions that share the seed, but see
independent noise sequences, play the same actions with probability at least `1 - ρ`. Its expected
regret (`SeededPolicy.expectedRegret`) is `n sup_{a ∈ 𝒜} ⟨θ, a⟩ - 𝔼[∑_{t ≤ n} ⟨θ, a_t⟩]`.

## Main definitions

* `History d t`: the histories of `t` rounds, `Fin t → ℝ^d × ℝ`.
* `SeededPolicy Ω d 𝒜`: a seed law on `Ω` and actions in `𝒜` that are measurable functions of the
  seed and of the history.
* `run g θ η n`: the history of `n` rounds of the action rule `g` with the parameter `θ` and the
  noise sequence `η`.
* `SeededPolicy.IsReplicable π θ N n ρ`: `ρ`-replicability at horizon `n`.
* `SeededPolicy.expectedRegret π θ N n`: the expected regret at horizon `n`.

## Main statements

* `run_apply_fst`, `run_apply_snd`: the action and the reward of each round of a run.
* `measurable_run`: the history of a run is jointly measurable in the seed and the noise sequence.
* `SeededPolicy.isReplicable_zero_of_action_eq`: a seeded policy whose actions depend only on the
  seed and the round is `0`-replicable.
* `SeededPolicy.expectedRegret_of_action_eq`: the expected regret of such a policy.
* `SeededPolicy.measurable_integral_sum`, `SeededPolicy.integrable_integral_sum`: for probability
  measures `N_t`, the expected total mean reward given the seed is a measurable function of the
  seed, and an integrable one when `⟨θ, ·⟩` is bounded on `𝒜`, so that
  `SeededPolicy.expectedRegret` is an expectation.

## Conventions

Vectors of `ℝ^d` are maps `Fin d → ℝ` and `⟨θ, a⟩` is `θ ⬝ᵥ a`, as in
`CSLibExt.MachineLearning.LinearBandit.LinUCB`. Rounds are counted from `0`: the coordinate `s` of
a history holds round `s + 1`, `action r t h` is the action of round `t + 1` after the history `h`
of the first `t` rounds, and `η t` is the noise of round `t + 1`, with law `N t`.

## References

* [H. Esfandiari, A. Kalavasis, A. Karbasi, A. Krause, V. Mirrokni and G. Velegkas,
  *Replicable Bandits* (Definition 1, p. 2, and Section 5, p. 7)][esfandiari2023replicable]
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset

namespace Cslib.MachineLearning.LinearBandit

variable {d : ℕ}

/-- A history of `t` rounds of a `d`-dimensional linear bandit: the actions `a_1, …, a_t ∈ ℝ^d`
and the rewards `x_1, …, x_t ∈ ℝ`, as a map `Fin t → (Fin d → ℝ) × ℝ` whose coordinate `s` holds
round `s + 1`, the pair `(a_{s+1}, x_{s+1})`. It carries the product of the Borel σ-algebras. -/
abbrev History (d t : ℕ) : Type := Fin t → (Fin d → ℝ) × ℝ

/-- **Seeded linear-bandit policy.** Fix a dimension `d`, a measurable space `Ω` and an action set
`𝒜 ⊆ ℝ^d`. A seeded policy on `𝒜` is a probability measure `ξ` on `Ω` (`seedLaw`), the law of the
seed, together with an action `action r t h ∈ 𝒜` for each seed `r ∈ Ω`, each round `t + 1` and
each history `h` of the first `t` rounds, such that for every `t` the map `(r, h) ↦ action r t h`
is measurable for the product σ-algebra on `Ω × History d t`. An execution draws a seed `r` from
`ξ` once and then plays, at round `t + 1`, the action `action r t h`, where `h` is the history of
its first `t` rounds. Vectors of `ℝ^d` are maps `Fin d → ℝ`.

Source: [H. Esfandiari, A. Kalavasis, A. Karbasi, A. Krause, V. Mirrokni and G. Velegkas,
*Replicable Bandits* (Definition 1, p. 2, and Section 5, p. 7)][esfandiari2023replicable], where
the action of each round is a function of the earlier actions and rewards and of the internal
randomness, and is chosen from the action set. The source puts no σ-algebra on the internal
randomness; the joint measurability is added here. -/
structure SeededPolicy (Ω : Type*) [MeasurableSpace Ω] (d : ℕ) (𝒜 : Set (Fin d → ℝ)) where
  /-- The law `ξ` of the seed. -/
  seedLaw : Measure Ω
  /-- The law of the seed is a probability measure. -/
  isProbabilityMeasure_seedLaw : IsProbabilityMeasure seedLaw
  /-- The action `action r t h` played at round `t + 1` with the seed `r` after the history `h` of
  the first `t` rounds. -/
  action : Ω → (t : ℕ) → History d t → Fin d → ℝ
  /-- Every action lies in the action set `𝒜`. -/
  action_mem (r : Ω) (t : ℕ) (h : History d t) : action r t h ∈ 𝒜
  /-- The action of each round is jointly measurable in the seed and the history. -/
  measurable_action (t : ℕ) : Measurable fun p : Ω × History d t ↦ action p.1 t p.2

attribute [instance] SeededPolicy.isProbabilityMeasure_seedLaw

/-- **Run of an action rule on a linear bandit.** Let `g` be an action rule, where `g t h ∈ ℝ^d`
is the action of round `t + 1` after a history `h` of `t` rounds, let `θ ∈ ℝ^d` and let
`η_1, η_2, … ∈ ℝ` be noise values. Then `run g θ η n` is the history of `n` rounds in which round
`t + 1` plays the action `a = g t h`, where `h` is the history of the first `t` rounds, and
receives the reward `⟨θ, a⟩ + η_{t+1}`; for `n = 0` it is the empty history. In Lean, `η t` is the
noise of round `t + 1` and `⟨θ, a⟩` is `θ ⬝ᵥ a`. -/
noncomputable def run (g : (t : ℕ) → History d t → Fin d → ℝ) (θ : Fin d → ℝ) (η : ℕ → ℝ) :
    (n : ℕ) → History d n
  | 0 => default
  | n + 1 => Fin.snoc (run g θ η n) (g n (run g θ η n), θ ⬝ᵥ g n (run g θ η n) + η n)

section Run

variable (g : (t : ℕ) → History d t → Fin d → ℝ) (θ : Fin d → ℝ) (η : ℕ → ℝ)

theorem run_succ (n : ℕ) :
    run g θ η (n + 1) =
      Fin.snoc (run g θ η n) (g n (run g θ η n), θ ⬝ᵥ g n (run g θ η n) + η n) :=
  rfl

/- The action of round `u + 1` of a run is the action rule's choice after the first `u` rounds. -/
theorem run_apply_fst : ∀ (n : ℕ) (u : Fin n), (run g θ η n u).1 = g u (run g θ η u)
  | 0, u => u.elim0
  | n + 1, u => by
    induction u using Fin.lastCases with
    | last => rw [run_succ, Fin.snoc_last]; rfl
    | cast u => rw [run_succ, Fin.snoc_castSucc]; exact run_apply_fst n u

/- The reward of round `u + 1` of a run is `⟨θ, a⟩ + η_{u+1}` for the action `a` of that round. -/
theorem run_apply_snd : ∀ (n : ℕ) (u : Fin n),
    (run g θ η n u).2 = θ ⬝ᵥ g u (run g θ η u) + η u
  | 0, u => u.elim0
  | n + 1, u => by
    induction u using Fin.lastCases with
    | last => rw [run_succ, Fin.snoc_last]; rfl
    | cast u => rw [run_succ, Fin.snoc_castSucc]; exact run_apply_snd n u

end Run

/- For an action rule `G r` that is jointly measurable in a parameter `r` and the history, the
history of `n` rounds is jointly measurable in the parameter and the noise sequence. -/
theorem measurable_run {Ω : Type*} [MeasurableSpace Ω]
    {G : Ω → (t : ℕ) → History d t → Fin d → ℝ}
    (hG : ∀ t, Measurable fun p : Ω × History d t ↦ G p.1 t p.2) (θ : Fin d → ℝ) :
    ∀ n, Measurable fun q : Ω × (ℕ → ℝ) ↦ run (G q.1) θ q.2 n
  | 0 => measurable_const
  | n + 1 => by
    have ih := measurable_run hG θ n
    have ha : Measurable fun q : Ω × (ℕ → ℝ) ↦ G q.1 n (run (G q.1) θ q.2 n) :=
      (hG n).comp (measurable_fst.prodMk ih)
    have hx : Measurable fun q : Ω × (ℕ → ℝ) ↦ θ ⬝ᵥ G q.1 n (run (G q.1) θ q.2 n) + q.2 n :=
      ((continuous_const.dotProduct continuous_id).measurable.comp ha).add
        ((measurable_pi_apply n).comp measurable_snd)
    refine measurable_pi_iff.2 fun i ↦ ?_
    induction i using Fin.lastCases with
    | last =>
      simp only [run_succ, Fin.snoc_last]
      exact ha.prodMk hx
    | cast i =>
      simp only [run_succ, Fin.snoc_castSucc]
      exact (measurable_pi_apply i).comp ih

namespace SeededPolicy

variable {Ω : Type*} [MeasurableSpace Ω] {𝒜 : Set (Fin d → ℝ)} (π : SeededPolicy Ω d 𝒜)

/- For each seed and each round, the action is a measurable function of the history. -/
theorem measurable_action_apply (r : Ω) (t : ℕ) : Measurable (π.action r t) :=
  (π.measurable_action t).comp measurable_prodMk_left

/- Every action of a run of the policy of a seed lies in the action set. -/
theorem run_apply_fst_mem (θ : Fin d → ℝ) (η : ℕ → ℝ) (r : Ω) (n : ℕ) (u : Fin n) :
    (run (π.action r) θ η n u).1 ∈ 𝒜 := by
  rw [run_apply_fst]
  exact π.action_mem r u _

/-- **Replicability on a linear bandit.** Let `π` be a seeded policy on `𝒜 ⊆ ℝ^d` with seed law
`ξ`, let `θ ∈ ℝ^d`, let `N_1, N_2, …` be measures on `ℝ`, let `n` be a horizon and let `ρ ∈ ℝ`.
Let `N^∞ = ⊗_t N_t` be the law of a noise sequence `η = (η_1, η_2, …)` with independent
coordinates `η_t ~ N_t` (`Measure.infinitePi N`), and for a seed `r` let `a_t(r, η)` be the action
of round `t` of `run (π.action r) θ η n`, the execution with the seed `r` on the linear bandit with
parameter `θ`, which gives the reward `⟨θ, a⟩ + η_t` to the action `a` played at round `t`. The
policy is `ρ`-replicable at horizon `n` on this bandit when

`1 - ρ ≤ ∫ (N^∞ ⊗ N^∞) {(η, η') : a_t(r, η) = a_t(r, η') for t = 1, …, n} dξ(r)`:

two executions that share the seed `r ~ ξ`, but see independent noise sequences `η, η' ~ N^∞`,
play the same actions in rounds `1, …, n` with probability at least `1 - ρ`. The integral is the
lower Lebesgue integral of `[0, ∞]`-valued functions (`lintegral`), and the left side is
`ENNReal.ofReal (1 - ρ)`, which is `0` for `ρ ≥ 1`. `Measure.infinitePi N` is the product measure
when every `N_t` is a probability measure, and the zero measure otherwise. In Lean, `N t` is the
law of the noise of round `t + 1`.

Source: [H. Esfandiari, A. Kalavasis, A. Karbasi, A. Krause, V. Mirrokni and G. Velegkas,
*Replicable Bandits* (Definition 1, p. 2, and Section 5, p. 7)][esfandiari2023replicable]:
Definition 1 for stochastic multi-armed bandits, with the noise of Section 5, a random variable
independent of any other source of randomness, in place of the reward laws. -/
def IsReplicable (θ : Fin d → ℝ) (N : ℕ → Measure ℝ) (n : ℕ) (ρ : ℝ) : Prop :=
  ENNReal.ofReal (1 - ρ) ≤ ∫⁻ r, ((Measure.infinitePi N).prod (Measure.infinitePi N))
    {p | ∀ t, (run (π.action r) θ p.1 n t).1 = (run (π.action r) θ p.2 n t).1} ∂π.seedLaw

/-- **Expected regret on a linear bandit.** Let `π` be a seeded policy on `𝒜 ⊆ ℝ^d` with seed law
`ξ`, let `θ ∈ ℝ^d`, let `N_1, N_2, …` be measures on `ℝ` and let `n` be a horizon. With
`N^∞ = ⊗_t N_t` (`Measure.infinitePi N`) and `a_t(r, η)` the action of round `t` of
`run (π.action r) θ η n`, the expected regret of `π` at horizon `n` is

`n sup_{a ∈ 𝒜} ⟨θ, a⟩ - ∫ ∫ ∑_{t=1}^n ⟨θ, a_t(r, η)⟩ dN^∞(η) dξ(r)`,

the expectation being over the seed `r ~ ξ` and, independently, the noise sequence `η ~ N^∞`. The
supremum is `sSup` in `ℝ`, which is `0` for an empty set or a set that is not bounded above, and
the integrals are Bochner integrals. `Measure.infinitePi N` is the product measure when every `N_t`
is a probability measure, and the zero measure otherwise.

Source: [H. Esfandiari, A. Kalavasis, A. Karbasi, A. Krause, V. Mirrokni and G. Velegkas,
*Replicable Bandits* (Section 5, p. 7)][esfandiari2023replicable], which writes the expected
regret as `𝔼[R_T] = T sup_{a ∈ 𝒜} ⟨θ⋆, a⟩ - 𝔼[∑_{t=1}^T ⟨θ⋆, a_t⟩]`. -/
noncomputable def expectedRegret (θ : Fin d → ℝ) (N : ℕ → Measure ℝ) (n : ℕ) : ℝ :=
  n * sSup ((fun b ↦ θ ⬝ᵥ b) '' 𝒜) -
    ∫ r, ∫ η, ∑ t : Fin n, θ ⬝ᵥ (run (π.action r) θ η n t).1 ∂Measure.infinitePi N ∂π.seedLaw

/- Every seeded policy is `ρ`-replicable for `ρ ≥ 1`. -/
theorem isReplicable_of_one_le (θ : Fin d → ℝ) (N : ℕ → Measure ℝ) (n : ℕ) {ρ : ℝ}
    (hρ : 1 ≤ ρ) : π.IsReplicable θ N n ρ := by
  rw [IsReplicable, ENNReal.ofReal_of_nonpos (by linarith)]
  exact zero_le

/- Replicability for `ρ` gives replicability for every larger `ρ'`. -/
theorem IsReplicable.mono {π : SeededPolicy Ω d 𝒜} {θ : Fin d → ℝ} {N : ℕ → Measure ℝ} {n : ℕ}
    {ρ ρ' : ℝ} (h : π.IsReplicable θ N n ρ) (hρ : ρ ≤ ρ') : π.IsReplicable θ N n ρ' :=
  (ENNReal.ofReal_le_ofReal (by linarith)).trans h

/-- **Seeded linear-bandit policies whose actions ignore the history are replicable.** Let `π` be
a seeded policy on `𝒜 ⊆ ℝ^d` whose action at each round depends only on the seed and the round, not
on the history: `action r t h = action r t h'` for every seed `r`, round `t + 1` and histories `h`,
`h'` of the first `t` rounds. Then for every `θ ∈ ℝ^d`, all probability measures `N_1, N_2, …` on
`ℝ` and every horizon `n`, `π` is `0`-replicable (`IsReplicable`): two executions that share the
seed play the same actions, whatever the noise.

Source: [H. Esfandiari, A. Kalavasis, A. Karbasi, A. Krause, V. Mirrokni and G. Velegkas,
*Replicable Bandits* (Section 1, p. 2)][esfandiari2023replicable], which remarks, for multi-armed
bandits, that an algorithm that always pulls the same arm, or plays the arms in a sequence
determined by the shared random seed, is replicable. -/
theorem isReplicable_zero_of_action_eq
    (hπ : ∀ (r : Ω) (t : ℕ) (h h' : History d t), π.action r t h = π.action r t h')
    (θ : Fin d → ℝ) (N : ℕ → Measure ℝ) [∀ t, IsProbabilityMeasure (N t)] (n : ℕ) :
    π.IsReplicable θ N n 0 := by
  have key : ∀ r, {p : (ℕ → ℝ) × (ℕ → ℝ) |
      ∀ t, (run (π.action r) θ p.1 n t).1 = (run (π.action r) θ p.2 n t).1} = Set.univ :=
    fun r ↦ Set.eq_univ_of_forall fun p t ↦ by
      rw [run_apply_fst, run_apply_fst]
      exact hπ _ _ _ _
  simp [IsReplicable, key]

/- For probability measures `N_1, N_2, …` and a seeded policy whose action at round `t + 1` is
`g r t`, a function of the seed `r` and the round only, the expected regret at horizon `n` is
`n sup_{a ∈ 𝒜} ⟨θ, a⟩ - ∫ ∑_{t < n} ⟨θ, g r t⟩ dξ(r)`. -/
theorem expectedRegret_of_action_eq {g : Ω → ℕ → Fin d → ℝ} (hg : ∀ r t h, π.action r t h = g r t)
    (θ : Fin d → ℝ) (N : ℕ → Measure ℝ) [∀ t, IsProbabilityMeasure (N t)] (n : ℕ) :
    π.expectedRegret θ N n =
      n * sSup ((fun b ↦ θ ⬝ᵥ b) '' 𝒜) - ∫ r, ∑ t : Fin n, θ ⬝ᵥ g r t ∂π.seedLaw := by
  simp [expectedRegret, run_apply_fst, hg]

/- For probability measures `N_t`, the expected total mean reward of the first `n` rounds given
the seed is a measurable function of the seed. -/
theorem measurable_integral_sum (θ : Fin d → ℝ) (N : ℕ → Measure ℝ)
    [∀ t, IsProbabilityMeasure (N t)] (n : ℕ) :
    Measurable fun r ↦
      ∫ η, ∑ t : Fin n, θ ⬝ᵥ (run (π.action r) θ η n t).1 ∂Measure.infinitePi N := by
  have hrun := measurable_run π.measurable_action θ n
  have h1 : ∀ t : Fin n, Measurable fun q : Ω × (ℕ → ℝ) ↦ (run (π.action q.1) θ q.2 n t).1 :=
    fun t ↦ ((measurable_pi_apply t).comp hrun).fst
  have hF : Measurable fun q : Ω × (ℕ → ℝ) ↦ ∑ t : Fin n, θ ⬝ᵥ (run (π.action q.1) θ q.2 n t).1 :=
    Finset.measurable_sum _ fun t _ ↦
      (continuous_const.dotProduct continuous_id).measurable.comp (h1 t)
  exact (hF.stronglyMeasurable.integral_prod_right' (ν := Measure.infinitePi N)).measurable

/- If `|⟨θ, a⟩| ≤ B` for every `a ∈ 𝒜` and the `N_t` are probability measures, the expected total
mean reward of the first `n` rounds given the seed is an integrable function of the seed. -/
theorem integrable_integral_sum {θ : Fin d → ℝ} {B : ℝ} (hB : ∀ a ∈ 𝒜, |θ ⬝ᵥ a| ≤ B)
    (N : ℕ → Measure ℝ) [∀ t, IsProbabilityMeasure (N t)] (n : ℕ) :
    Integrable (fun r ↦
      ∫ η, ∑ t : Fin n, θ ⬝ᵥ (run (π.action r) θ η n t).1 ∂Measure.infinitePi N) π.seedLaw := by
  refine Integrable.of_bound (π.measurable_integral_sum θ N n).aestronglyMeasurable (n * B)
    (ae_of_all _ fun r ↦ ?_)
  have hη : ∀ η, ‖∑ t : Fin n, θ ⬝ᵥ (run (π.action r) θ η n t).1‖ ≤ n * B := fun η ↦ by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ t : Fin n, ‖θ ⬝ᵥ (run (π.action r) θ η n t).1‖ ≤ ∑ _t : Fin n, B :=
          sum_le_sum fun t _ ↦ hB _ (π.run_apply_fst_mem θ η r n t)
      _ = n * B := by simp
  calc ‖∫ η, ∑ t : Fin n, θ ⬝ᵥ (run (π.action r) θ η n t).1 ∂Measure.infinitePi N‖
      ≤ n * B * (Measure.infinitePi N).real Set.univ :=
        norm_integral_le_of_norm_le_const (ae_of_all _ hη)
    _ = n * B := by simp

end SeededPolicy

end Cslib.MachineLearning.LinearBandit
