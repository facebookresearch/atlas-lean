/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.MarkovChain.RewardPathLaw

/-!
# Conditional mean of a transition reward given the states

For a matrix `P` on a finite set `S` of states (`P s' s` the probability of moving from `s` to
`s'`) and reward laws `q s' s` on the transitions, the finite-horizon law `pathLaw P q n s` of the
first `n + 1` states and `n` rewards draws each reward from the law of its transition,
independently of everything else. So, given the states, the reward `r_t` of the transition from
`x_t` to `x_{t+1}` has the mean `m(x_{t+1}, x_t) = ∫ r ∂q x_{t+1} x_t`:
`integral_mul_reward_pathLaw` states that the integral of `f(x₀, …, x_n) r_t` against
`pathLaw P q n s` equals that of `f(x₀, …, x_n) m(x_{t+1}, x_t)`, for every function `f` of the
states.

## Main results

* `integral_mul_reward_pathLaw`.

## Implementation notes

By induction on the horizon with `integral_pathLaw_succ`: the first reward is integrated against
its own law, and a later reward is the corresponding reward of the rest of the path, which starts,
almost surely, at the second state. Supporting public lemmas: `ae_pathLaw_state_zero`,
`integrable_reward_pathLaw`.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace MathlibExt.Probability.MarkovChain.RewardConditionalMean

open MathlibExt.Probability.MarkovChain.RewardPathLaw

variable {S : Type*} [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]
  {P : Matrix S S ℝ} {q : S → S → Measure ℝ}

-- Under `pathLaw P q n s` the path starts at `s` almost surely.
theorem ae_pathLaw_state_zero (n : ℕ) (s : S) : ∀ᵐ z ∂pathLaw P q n s, z.1 0 = s := by
  have hmeas : MeasurableSet {z : (Fin (n + 1) → S) × (Fin n → ℝ) | z.1 0 ≠ s} :=
    ((measurableSet_singleton s).compl).preimage ((measurable_pi_apply 0).comp measurable_fst)
  rw [ae_iff]
  cases n with
  | zero =>
    simp [pathLaw]
  | succ n =>
    simp only [ne_eq] at hmeas ⊢
    rw [pathLaw, FunLike.coe_sum, Finset.sum_apply]
    refine Finset.sum_eq_zero fun s' _ => ?_
    rw [smul_apply, Measure.map_apply (measurable_consStep s n) hmeas]
    have : consStep s ⁻¹' {z : (Fin (n + 2) → S) × (Fin (n + 1) → ℝ) | ¬z.1 0 = s} = ∅ := by
      ext z
      simp [consStep]
    simp [this]

-- Functions of the states are bounded.
private theorem exists_bound {X : Type*} [Finite X] (f : X → ℝ) : ∃ C, ∀ x, ‖f x‖ ≤ C := by
  cases nonempty_fintype X
  exact ⟨∑ x, ‖f x‖, fun x => Finset.single_le_sum (fun y _ => norm_nonneg (f y))
    (Finset.mem_univ x)⟩

omit [MeasurableSingletonClass S] in
-- Every reward is integrable under the finite-horizon law.
theorem integrable_reward_pathLaw [∀ i j, IsFiniteMeasure (q i j)]
    (hq : ∀ i j, Integrable (fun r : ℝ => r) (q i j)) (n : ℕ) (s : S) (t : Fin n) :
    Integrable (fun z : (Fin (n + 1) → S) × (Fin n → ℝ) => z.2 t) (pathLaw P q n s) := by
  induction n generalizing s with
  | zero => exact t.elim0
  | succ n ih =>
    refine ⟨((measurable_pi_apply t).comp measurable_snd).aestronglyMeasurable, ?_⟩
    have hF : Measurable fun z : (Fin (n + 2) → S) × (Fin (n + 1) → ℝ) => ‖z.2 t‖ₑ :=
      ((measurable_pi_apply t).comp measurable_snd).eNorm
    rw [hasFiniteIntegral_iff_eNorm, lintegral_pathLaw_succ n s hF]
    refine ENNReal.sum_lt_top.2 fun s' _ => ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
    cases t using Fin.cases with
    | zero =>
      have h := (hq s' s).2
      rw [hasFiniteIntegral_iff_eNorm] at h
      have : ∫⁻ z, ‖(consStep s z).2 0‖ₑ ∂(q s' s).prod (pathLaw P q n s') =
          ∫⁻ z, ‖z.1‖ₑ * 1 ∂(q s' s).prod (pathLaw P q n s') := by
        simp [consStep]
      have hf : AEMeasurable (fun r : ℝ => ‖r‖ₑ) (q s' s) :=
        (measurable_id.eNorm : Measurable fun r : ℝ => ‖r‖ₑ).aemeasurable
      have hg : AEMeasurable (fun _ : (Fin (n + 1) → S) × (Fin n → ℝ) => (1 : ℝ≥0∞))
          (pathLaw P q n s') := aemeasurable_const
      rw [this, lintegral_prod_mul hf hg]
      simpa using ENNReal.mul_lt_top h (measure_lt_top _ _)
    | succ t =>
      have h := (ih s' t).2
      rw [hasFiniteIntegral_iff_eNorm] at h
      have : ∫⁻ z, ‖(consStep s z).2 t.succ‖ₑ ∂(q s' s).prod (pathLaw P q n s') =
          ∫⁻ z, 1 * ‖z.2.2 t‖ₑ ∂(q s' s).prod (pathLaw P q n s') := by
        simp [consStep]
      have hf : AEMeasurable (fun _ : ℝ => (1 : ℝ≥0∞)) (q s' s) := aemeasurable_const
      have hg : AEMeasurable (fun w : (Fin (n + 1) → S) × (Fin n → ℝ) => ‖w.2 t‖ₑ)
          (pathLaw P q n s') :=
        (((measurable_pi_apply t).comp measurable_snd).eNorm :
          Measurable fun w : (Fin (n + 1) → S) × (Fin n → ℝ) => ‖w.2 t‖ₑ).aemeasurable
      rw [this, lintegral_prod_mul hf hg]
      simpa using ENNReal.mul_lt_top (measure_lt_top _ _) h

/-- **Conditional mean of a transition reward given the states.** Let $S$ be a finite set of
states, with a σ-algebra containing the singletons, let $P$ be a matrix with nonnegative entries
indexed by $S$, $P_{s's}$ the probability of moving from $s$ to $s'$, and let the reward laws
$q_{s's}$ be probability measures on $\mathbb R$ under which the reward is integrable, with means
$m_{s's} = \int r \, dq_{s's}(r)$. For a horizon $n$ and a starting state $s$, let $\pi$ be the
finite-horizon law of the first $n + 1$ states $x_0, \dots, x_n$ and the $n$ rewards
$r_0, \dots, r_{n-1}$ of the chain started at $s$, under which the states move by $P$ and the
reward $r_t$ is drawn from $q_{x_{t+1} x_t}$, independently. Then for every step $t < n$ and every
real function $f$ of the states,

$$\int f(x_0, \dots, x_n)\, r_t \, d\pi = \int f(x_0, \dots, x_n)\, m_{x_{t+1} x_t} \, d\pi .$$

Source: derived here. -/
theorem integral_mul_reward_pathLaw [∀ i j, IsProbabilityMeasure (q i j)] (hP : ∀ i j, 0 ≤ P i j)
    (hq : ∀ i j, Integrable (fun r : ℝ => r) (q i j)) (n : ℕ) (s : S) (t : Fin n)
    (f : (Fin (n + 1) → S) → ℝ) :
    ∫ z, f z.1 * z.2 t ∂pathLaw P q n s =
      ∫ z, f z.1 * ∫ r, r ∂q (z.1 t.succ) (z.1 t.castSucc) ∂pathLaw P q n s := by
  induction n generalizing s with
  | zero => exact t.elim0
  | succ n ih =>
    have hmf : ∀ {k : ℕ} (g : (Fin (k + 1) → S) → ℝ), Measurable g := fun g =>
      measurable_of_countable g
    have hbd : ∀ {k : ℕ} (s'' : S) (g : (Fin (k + 1) → S) → ℝ),
        Integrable (fun w : (Fin (k + 1) → S) × (Fin k → ℝ) => g w.1) (pathLaw P q k s'') :=
      fun s'' g => by
        obtain ⟨C, hC⟩ := exists_bound g
        exact Integrable.of_bound ((hmf g).comp measurable_fst).aestronglyMeasurable C
          (Filter.Eventually.of_forall fun w => hC w.1)
    have hbdr : ∀ {k : ℕ} (s'' : S) (g : (Fin (k + 1) → S) → ℝ) (u : Fin k),
        Integrable (fun w : (Fin (k + 1) → S) × (Fin k → ℝ) => g w.1 * w.2 u)
          (pathLaw P q k s'') := fun s'' g u => by
      obtain ⟨C, hC⟩ := exists_bound g
      exact (integrable_reward_pathLaw hq _ s'' u).bdd_mul
        ((hmf g).comp measurable_fst).aestronglyMeasurable
        (Filter.Eventually.of_forall fun w => hC w.1)
    -- the mean of each transition, as a function of the states
    let m : (Fin (n + 2) → S) → ℝ := fun x => ∫ r, r ∂q (x t.succ) (x t.castSucc)
    have hF1 : Measurable fun z : (Fin (n + 2) → S) × (Fin (n + 1) → ℝ) => f z.1 * z.2 t :=
      ((hmf f).comp measurable_fst).mul ((measurable_pi_apply t).comp measurable_snd)
    have hF2 : Measurable fun z : (Fin (n + 2) → S) × (Fin (n + 1) → ℝ) => f z.1 * m z.1 :=
      ((hmf f).comp measurable_fst).mul ((hmf m).comp measurable_fst)
    have hint1 : ∀ s', Integrable (fun z => f (consStep s z).1 * (consStep s z).2 t)
        ((q s' s).prod (pathLaw P q n s')) := by
      intro s'
      cases t using Fin.cases with
      | zero =>
        have h := (hq s' s).mul_prod (hbd s' fun x => f (Fin.cons s x))
        refine h.congr (Filter.Eventually.of_forall fun z => ?_)
        simp [consStep, mul_comm]
      | succ t =>
        have h := (integrable_const (μ := q s' s) (1 : ℝ)).mul_prod
          (hbdr s' (fun x => f (Fin.cons s x)) t)
        refine h.congr (Filter.Eventually.of_forall fun z => ?_)
        simp [consStep]
    have hint2 : ∀ s', Integrable (fun z => f (consStep s z).1 * m (consStep s z).1)
        ((q s' s).prod (pathLaw P q n s')) := by
      intro s'
      have h := (integrable_const (μ := q s' s) (1 : ℝ)).mul_prod
        (hbd s' fun x => f (Fin.cons s x) * m (Fin.cons s x))
      refine h.congr (Filter.Eventually.of_forall fun z => ?_)
      simp [consStep]
    rw [integral_pathLaw_succ hP n s hF1 hint1, integral_pathLaw_succ hP n s hF2 hint2]
    refine Finset.sum_congr rfl fun s' _ => ?_
    congr 1
    cases t using Fin.cases with
    | zero =>
      have h1 : ∫ z, f (consStep s z).1 * (consStep s z).2 0 ∂(q s' s).prod (pathLaw P q n s') =
          (∫ r, r ∂q s' s) * ∫ w, f (Fin.cons s w.1) ∂pathLaw P q n s' := by
        rw [← integral_prod_mul (fun r : ℝ => r)
          (fun w : (Fin (n + 1) → S) × (Fin n → ℝ) => f (Fin.cons s w.1))]
        exact integral_congr_ae (Filter.Eventually.of_forall fun z => by simp [consStep, mul_comm])
      have h2 : ∫ z, f (consStep s z).1 * m (consStep s z).1 ∂(q s' s).prod (pathLaw P q n s') =
          ∫ w, f (Fin.cons s w.1) * ∫ r, r ∂q (w.1 0) s ∂pathLaw P q n s' := by
        rw [← (by simp : (q s' s).real Set.univ • ∫ w, f (Fin.cons s w.1) * ∫ r, r ∂q (w.1 0) s
          ∂pathLaw P q n s' = ∫ w, f (Fin.cons s w.1) * ∫ r, r ∂q (w.1 0) s ∂pathLaw P q n s'),
          ← integral_fun_snd (fun w : (Fin (n + 1) → S) × (Fin n → ℝ) =>
            f (Fin.cons s w.1) * ∫ r, r ∂q (w.1 0) s)]
        exact integral_congr_ae (Filter.Eventually.of_forall fun z => by simp [consStep, m])
      rw [h1, h2]
      rw [integral_congr_ae ((ae_pathLaw_state_zero n s').mono fun w hw => by
        simp only [hw] : (fun w : (Fin (n + 1) → S) × (Fin n → ℝ) =>
          f (Fin.cons s w.1) * ∫ r, r ∂q (w.1 0) s) =ᵐ[pathLaw P q n s']
            fun w => f (Fin.cons s w.1) * ∫ r, r ∂q s' s), integral_mul_const, mul_comm]
    | succ t =>
      have h1 : ∫ z, f (consStep s z).1 * (consStep s z).2 t.succ
            ∂(q s' s).prod (pathLaw P q n s') =
          ∫ w, f (Fin.cons s w.1) * w.2 t ∂pathLaw P q n s' := by
        rw [← (by simp : (q s' s).real Set.univ • ∫ w, f (Fin.cons s w.1) * w.2 t
          ∂pathLaw P q n s' = ∫ w, f (Fin.cons s w.1) * w.2 t ∂pathLaw P q n s'),
          ← integral_fun_snd (fun w : (Fin (n + 1) → S) × (Fin n → ℝ) =>
            f (Fin.cons s w.1) * w.2 t)]
        exact integral_congr_ae (Filter.Eventually.of_forall fun z => by simp [consStep])
      have h2 : ∫ z, f (consStep s z).1 * m (consStep s z).1 ∂(q s' s).prod (pathLaw P q n s') =
          ∫ w, f (Fin.cons s w.1) * ∫ r, r ∂q (w.1 t.succ) (w.1 t.castSucc)
            ∂pathLaw P q n s' := by
        rw [← (by simp : (q s' s).real Set.univ • ∫ w, f (Fin.cons s w.1) *
          ∫ r, r ∂q (w.1 t.succ) (w.1 t.castSucc) ∂pathLaw P q n s' = ∫ w, f (Fin.cons s w.1) *
          ∫ r, r ∂q (w.1 t.succ) (w.1 t.castSucc) ∂pathLaw P q n s'),
          ← integral_fun_snd (fun w : (Fin (n + 1) → S) × (Fin n → ℝ) =>
            f (Fin.cons s w.1) * ∫ r, r ∂q (w.1 t.succ) (w.1 t.castSucc))]
        refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
        simp [consStep, m]
      rw [h1, h2]
      exact ih s' t fun x => f (Fin.cons s x)

end MathlibExt.Probability.MarkovChain.RewardConditionalMean
