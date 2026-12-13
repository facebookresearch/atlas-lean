/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.FiniteMarkovChainConstruction
public import MathlibExt.Probability.ErgodicMarkovChain
public import MathlibExt.Probability.MarkovChainPathMeasure
public import Mathlib.Probability.Process.HittingTime
import MathlibExt.Probability.MarkovPropertyChain
import MathlibExt.Probability.MarkovChain.AbsorptionProbability
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# First entry of a finite Markov chain into a set

Let `P` be a stochastic matrix on the finite state space `{0, …, M}`, let `ℙ_x` be the law on
path space of its Markov chain started at `x` (the canonical Markov chain measure), and let
`T = inf {n ≥ 0 : X_n ∈ A}` be the first entry time of the chain into a set `A` of states, with
`inf ∅ = ∞` (Mathlib's `hittingAfter`). If the chain enters `A` with positive probability from
every state outside `A`, the tail of `T` decays geometrically, uniformly in the starting state,
and `T` has finite mean. If it enters `A` almost surely from every state, the probability that the
first state visited in `A` lies in a set `B ⊆ A` is the unique solution of the Dirichlet problem
with boundary values `1_B`, and the mean of `T` is the unique solution of the Poisson problem.

## Main results

* `exists_measure_lt_hittingAfter_le_pow`: the geometric tail and the finite mean of `T`.
* `measure_hittingAfter_mem_unique`: the Dirichlet equation for the first state visited in `A`.
* `lintegral_hittingAfter_unique`: the Poisson equation for the mean of `T`.

## Implementation notes

The three results only use one step of the Markov property:
`(ℙ_x (θ⁻¹ E)).toReal = ∑_y P(x, y) (ℙ_y E).toReal` for the time shift `θ` by one step and every
measurable set `E` of paths (`measureReal_preimage_shiftPath_one`), obtained by integrating
`markov_property_full` at time `1`. Iterating it gives the law `ℙ_x(X_n = z) = Pⁿ(x, z)` of the
chain at time `n` (`measureReal_eval_eq_matPow`). The probabilities `q_n(x) = ℙ_x(T > n)` satisfy
`q_{n+1}(x) = ∑_y P(x, y) q_n(y)` outside `A` and vanish on `A`, which gives the geometric tail.
The mean of $T$ is the sum of its tail probabilities. For uniqueness in both boundary problems we
use `Matrix.eq_of_harmonic`. Almost-sure entry gives its reachability hypothesis: for each state
$x\notin A$, there are a time $n$ and a state $a\in A$ such that $P^n(x,a)>0$.

No closedness of `A` is needed: the first entry time and the first state visited in `A` only depend
on the path up to its entry into `A`, so only on the rows of `P` indexed outside `A`. The uniqueness
argument is the maximum principle, as in the proof of Levin and Peres, Proposition 9.1.

Public helpers: `measure_congr_of_eval_zero`, `measure_eval_zero_eq`,
`measure_eq_zero_of_eval_zero`, `measureReal_eval_one`, `measureReal_preimage_shiftPath_one`,
`measureReal_eval_eq_matPow`, `lt_hittingAfter_coord_iff`, `hittingAfter_coord_eq_coe_iff`,
`measurableSet_lt_hittingAfter_coord`, `hittingAfter_coord_lt_top_iff`,
`exists_pow_pos_of_measure_hittingAfter_lt_top_pos` and `ae_hittingAfter_lt_top`.

## References

* R. Durrett, *Probability: Theory and Examples*, 5th ed., Cambridge University Press (2019),
  Section 5.2, Exercises 5.2.6, 5.2.7 and 5.2.11.
* D. A. Levin and Y. Peres, with contributions by E. L. Wilmer, *Markov Chains and Mixing Times*,
  2nd ed., American Mathematical Society (2017), Lemma 1.13 and Proposition 9.1.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace MathlibExt.Probability.FiniteMarkovChain

open MathlibExt.Probability.MarkovChainConstruction (markovChainMeasure)
open MathlibExt.Probability.MarkovChainPath (shiftPath measurable_shiftPath)

variable {M : ℕ}

-- The law on path space of the chain with transition matrix `P` started at `x`.
local notation "ℙ[" P ", " x "]" => markovChainMeasure (finiteChainKernel P) (Measure.dirac x)

/-! ### The chain started at a state -/

-- Under `ℙ_x` the path starts at `x`: two sets of paths that agree on the paths starting at `x`
-- have the same probability.
theorem measure_congr_of_eval_zero (P : StochasticMatrix M) (x : Fin (M + 1))
    {E F : Set (ℕ → Fin (M + 1))} (h : ∀ ω : ℕ → Fin (M + 1), ω 0 = x → (ω ∈ E ↔ ω ∈ F)) :
    ℙ[P, x] E = ℙ[P, x] F := by
  refine measure_congr ?_
  filter_upwards [ae_eval_zero_markovChainMeasure P x] with ω hω
  exact h ω hω

-- Under `ℙ_x` the path starts at `x`.
theorem measure_eval_zero_eq (P : StochasticMatrix M) (x : Fin (M + 1)) :
    ℙ[P, x] {ω | ω 0 = x} = 1 := by
  rw [measure_congr_of_eval_zero P x (F := Set.univ) fun ω hω => by simp [hω], measure_univ]

-- A set of paths none of which starts at `x` has probability `0` under `ℙ_x`.
theorem measure_eq_zero_of_eval_zero (P : StochasticMatrix M) (x : Fin (M + 1))
    {E : Set (ℕ → Fin (M + 1))} (h : ∀ ω ∈ E, ω 0 ≠ x) : ℙ[P, x] E = 0 := by
  rw [measure_congr_of_eval_zero P x (F := ∅) fun ω hω => by
    simp only [Set.mem_empty_iff_false, iff_false]
    exact fun hE => h ω hE hω, measure_empty]

private theorem measurableSet_eval_eq (n : ℕ) (z : Fin (M + 1)) :
    MeasurableSet {ω : ℕ → Fin (M + 1) | ω n = z} := by
  have h := (measurable_pi_apply n : Measurable fun ω : ℕ → Fin (M + 1) => ω n)
    (measurableSet_singleton z)
  exact h

/-! ### One step of the chain -/

-- From `x`, the first step goes to `y` with probability `P(x, y)`.
theorem measureReal_eval_one (P : StochasticMatrix M) (x y : Fin (M + 1)) :
    (ℙ[P, x] {ω | ω 1 = y}).toReal = P.prob x y := by
  have hmp := (isFiniteMarkovChain_markovChainMeasure P x).markov_prop 0 y
  have hint := integral_congr_ae hmp
  rw [integral_condExp ((Filtration.piLE (X := fun _ : ℕ => Fin (M + 1))).le 0)] at hint
  have hlhs : (∫ ω, (if ω (0 + 1) = y then (1 : ℝ) else 0) ∂ℙ[P, x]) =
      (ℙ[P, x] {ω | ω 1 = y}).toReal := by
    rw [← measureReal_def, ← integral_indicator_one (measurableSet_eval_eq 1 y)]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    by_cases h : ω 1 = y <;> simp [h]
  have hrhs : (∫ ω, P.prob (ω 0) y ∂ℙ[P, x]) = P.prob x y := by
    rw [integral_congr_ae (g := fun _ => P.prob x y) ?_, integral_const]
    · simp
    · filter_upwards [ae_eval_zero_markovChainMeasure P x] with ω hω
      rw [hω]
  rw [← hlhs, ← hrhs]
  exact hint

-- **One step of the Markov property.** The probability that the path shifted by one step lies in a
-- measurable set `E` is the average of `ℙ_y(E)` over the first step `y`.
theorem measureReal_preimage_shiftPath_one (P : StochasticMatrix M) (x : Fin (M + 1))
    {E : Set (ℕ → Fin (M + 1))} (hE : MeasurableSet E) :
    (ℙ[P, x] (shiftPath 1 ⁻¹' E)).toReal = ∑ y, P.prob x y * (ℙ[P, y] E).toReal := by
  classical
  have hYm : Measurable (E.indicator (1 : (ℕ → Fin (M + 1)) → ℝ)) :=
    measurable_one.indicator hE
  have hYb : ∃ C : ℝ, ∀ ω, |E.indicator (1 : (ℕ → Fin (M + 1)) → ℝ) ω| ≤ C :=
    ⟨1, fun ω => by
      by_cases h : ω ∈ E
      · simp [Set.indicator_of_mem h]
      · simp [Set.indicator_of_notMem h]⟩
  have hmp := MathlibExt.Probability.MarkovPropertyChain.markov_property_full (Fin (M + 1))
    (Measure.dirac x) (finiteChainKernel P) _ hYm hYb 1
  have hint := integral_congr_ae hmp
  rw [integral_condExp (MathlibExt.Probability.MarkovChainPath.pathFiltration_le_pi _ 1)] at hint
  have hcomp : (E.indicator (1 : (ℕ → Fin (M + 1)) → ℝ) ∘ shiftPath 1) =
      (shiftPath 1 ⁻¹' E).indicator 1 := by
    funext ω
    simp only [Function.comp_apply, Set.indicator_apply, Set.mem_preimage, Pi.one_apply]
  have hlhs : (∫ ω, (E.indicator (1 : (ℕ → Fin (M + 1)) → ℝ) ∘ shiftPath 1) ω ∂ℙ[P, x]) =
      (ℙ[P, x] (shiftPath 1 ⁻¹' E)).toReal := by
    rw [hcomp, integral_indicator_one (measurable_shiftPath 1 hE), measureReal_def]
  have hexp : ∀ y, MathlibExt.Probability.MarkovChainPath.markovExpectation (Fin (M + 1))
      (finiteChainKernel P) (E.indicator 1) y = (ℙ[P, y] E).toReal := by
    intro y
    unfold MathlibExt.Probability.MarkovChainPath.markovExpectation
    rw [integral_indicator_one hE, measureReal_def]
  have hpt : ∀ ω : ℕ → Fin (M + 1), MathlibExt.Probability.MarkovChainPath.markovExpectation
      (Fin (M + 1)) (finiteChainKernel P) (E.indicator 1) (ω 1) =
      ∑ y, (ℙ[P, y] E).toReal * {ω' : ℕ → Fin (M + 1) | ω' 1 = y}.indicator 1 ω := by
    intro ω
    rw [Finset.sum_eq_single (ω 1)]
    · simp [hexp]
    · intro b _ hb
      simp [Ne.symm hb]
    · simp
  have hrhs : (∫ ω, MathlibExt.Probability.MarkovChainPath.markovExpectation (Fin (M + 1))
      (finiteChainKernel P) (E.indicator 1) (ω 1) ∂ℙ[P, x]) =
      ∑ y, P.prob x y * (ℙ[P, y] E).toReal := by
    simp_rw [hpt]
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun y _ => ?_
      rw [integral_const_mul, integral_indicator_one (measurableSet_eval_eq 1 y),
        measureReal_def, measureReal_eval_one, mul_comm]
    · intro y _
      exact ((integrable_const (1 : ℝ)).indicator (measurableSet_eval_eq 1 y)).const_mul _
  rw [← hlhs, ← hrhs]
  exact hint

-- From `x`, the chain is at `z` at time `n` with probability `Pⁿ(x, z)`.
theorem measureReal_eval_eq_matPow (P : StochasticMatrix M) :
    ∀ (n : ℕ) (x z : Fin (M + 1)), (ℙ[P, x] {ω | ω n = z}).toReal = P.matPow n x z
  | 0, x, z => by
    by_cases hxz : x = z
    · subst hxz
      rw [measure_eval_zero_eq]
      simp [StochasticMatrix.matPow]
    · rw [measure_eq_zero_of_eval_zero P x fun ω hω => by
        rw [show ω 0 = z from hω]
        exact Ne.symm hxz]
      simp [StochasticMatrix.matPow, hxz]
  | n + 1, x, z => by
    have hset : {ω : ℕ → Fin (M + 1) | ω (n + 1) = z} = shiftPath 1 ⁻¹' {ω | ω n = z} := by
      ext ω
      change ω (n + 1) = z ↔ ω (1 + n) = z
      rw [Nat.add_comm 1 n]
    rw [hset, measureReal_preimage_shiftPath_one P x (measurableSet_eval_eq n z)]
    simp only [measureReal_eval_eq_matPow P n, StochasticMatrix.matPow]

/-! ### The first entry time -/

section FirstEntry

variable (A : Set (Fin (M + 1)))

-- The first entry time `T` into `A` exceeds `n` exactly when the path avoids `A` up to time `n`.
theorem lt_hittingAfter_coord_iff (ω : ℕ → Fin (M + 1)) (n : ℕ) :
    (n : WithTop ℕ) < hittingAfter (fun k (ω : ℕ → Fin (M + 1)) => ω k) A 0 ω ↔
      ∀ k ≤ n, ω k ∉ A := by
  rw [Nat.cast_withTop, ← not_le, hittingAfter_le_iff]
  simp

-- The first entry time into `A` is `n` exactly when the path is in `A` at time `n` and not before.
theorem hittingAfter_coord_eq_coe_iff (ω : ℕ → Fin (M + 1)) (n : ℕ) :
    hittingAfter (fun k (ω : ℕ → Fin (M + 1)) => ω k) A 0 ω = n ↔
      ω n ∈ A ∧ ∀ k < n, ω k ∉ A := by
  rw [Nat.cast_withTop, le_antisymm_iff, hittingAfter_le_iff, ← not_lt, hittingAfter_lt_iff]
  simp only [Set.mem_Icc, Set.mem_Ico, zero_le, true_and, not_exists, not_and]
  constructor
  · rintro ⟨⟨j, hjn, hj⟩, h⟩
    rcases lt_or_eq_of_le hjn with hlt | rfl
    · exact absurd hj (h j hlt)
    · exact ⟨hj, h⟩
  · rintro ⟨hn, h⟩
    exact ⟨⟨n, le_rfl, hn⟩, h⟩

-- The events `{T > n}` are measurable.
theorem measurableSet_lt_hittingAfter_coord (n : ℕ) :
    MeasurableSet {ω : ℕ → Fin (M + 1) |
      (n : WithTop ℕ) < hittingAfter (fun k (ω : ℕ → Fin (M + 1)) => ω k) A 0 ω} := by
  have h : {ω : ℕ → Fin (M + 1) |
      (n : WithTop ℕ) < hittingAfter (fun k (ω : ℕ → Fin (M + 1)) => ω k) A 0 ω} =
      ⋂ k, ⋂ (_ : k ≤ n), (fun ω : ℕ → Fin (M + 1) => ω k) ⁻¹' Aᶜ := by
    ext ω
    simp [lt_hittingAfter_coord_iff]
  rw [h]
  exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
    measurable_pi_apply k (Set.toFinite _).measurableSet

-- One step later: `T > n + 1` exactly when the path starts outside `A` and the path shifted by one
-- step has `T > n`.
private theorem lt_hittingAfter_succ_iff (ω : ℕ → Fin (M + 1)) (n : ℕ) :
    ((n + 1 : ℕ) : WithTop ℕ) < hittingAfter (fun k (ω : ℕ → Fin (M + 1)) => ω k) A 0 ω ↔
      ω 0 ∉ A ∧ (n : WithTop ℕ) <
        hittingAfter (fun k (ω : ℕ → Fin (M + 1)) => ω k) A 0 (shiftPath 1 ω) := by
  simp only [lt_hittingAfter_coord_iff, shiftPath]
  constructor
  · intro h
    exact ⟨h 0 (Nat.zero_le _), fun k hk => h (1 + k) (by omega)⟩
  · rintro ⟨h0, h⟩ k hk
    rcases k with _ | k
    · exact h0
    · have := h k (by omega)
      rwa [Nat.add_comm 1 k] at this

-- The tail probabilities vanish from a state of `A`.
private theorem measure_lt_hittingAfter_of_mem (P : StochasticMatrix M) {x : Fin (M + 1)}
    (hx : x ∈ A) (n : ℕ) :
    ℙ[P, x] {ω | (n : WithTop ℕ) < hittingAfter (fun k (ω : ℕ → Fin (M + 1)) => ω k) A 0 ω} =
      0 :=
  measure_eq_zero_of_eval_zero P x fun ω hω h0 =>
    ((lt_hittingAfter_coord_iff A ω n).1 hω) 0 (Nat.zero_le _) (h0 ▸ hx)

-- From a state outside `A`, `T > 0` almost surely.
private theorem measure_zero_lt_hittingAfter_of_notMem (P : StochasticMatrix M) {x : Fin (M + 1)}
    (hx : x ∉ A) :
    ℙ[P, x] {ω | ((0 : ℕ) : WithTop ℕ) <
      hittingAfter (fun k (ω : ℕ → Fin (M + 1)) => ω k) A 0 ω} = 1 := by
  rw [measure_congr_of_eval_zero P x (F := Set.univ) fun ω hω =>
    ⟨fun _ => Set.mem_univ ω, fun _ => (lt_hittingAfter_coord_iff A ω 0).2 fun k hk => by
      rw [Nat.le_zero.1 hk, hω]
      exact hx⟩, measure_univ]

-- From a state outside `A`, the tail probabilities satisfy the first-step equation.
private theorem measureReal_lt_hittingAfter_succ (P : StochasticMatrix M) {x : Fin (M + 1)}
    (hx : x ∉ A) (n : ℕ) :
    (ℙ[P, x] {ω | ((n + 1 : ℕ) : WithTop ℕ) <
      hittingAfter (fun k (ω : ℕ → Fin (M + 1)) => ω k) A 0 ω}).toReal =
      ∑ y, P.prob x y * (ℙ[P, y] {ω | (n : WithTop ℕ) <
        hittingAfter (fun k (ω : ℕ → Fin (M + 1)) => ω k) A 0 ω}).toReal := by
  rw [measure_congr_of_eval_zero P x (F := shiftPath 1 ⁻¹' {ω | (n : WithTop ℕ) <
      hittingAfter (fun k (ω : ℕ → Fin (M + 1)) => ω k) A 0 ω}) fun ω hω =>
    (lt_hittingAfter_succ_iff A ω n).trans (and_iff_right (by rw [hω]; exact hx)),
    measureReal_preimage_shiftPath_one P x (measurableSet_lt_hittingAfter_coord A n)]

end FirstEntry

/-! ### The mean of an `ℕ∞`-valued function -/

private theorem toENNReal_eq_tsum (t : WithTop ℕ) :
    ENat.toENNReal t = ∑' n : ℕ, if (n : WithTop ℕ) < t then (1 : ℝ≥0∞) else 0 := by
  induction t using WithTop.recTopCoe with
  | top =>
    simp only [Nat.cast_withTop, WithTop.coe_lt_top, ite_true]
    rw [ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero]
    exact ENat.toENNReal_top
  | coe k =>
    simp only [Nat.cast_withTop, WithTop.coe_lt_coe]
    rw [tsum_eq_sum (s := Finset.range k) fun n hn => by
      simp only [Finset.mem_range] at hn
      simp [hn]]
    rw [Finset.sum_congr rfl (g := fun _ => (1 : ℝ≥0∞)) fun n hn => by
      simp [Finset.mem_range.1 hn], Finset.sum_const, Finset.card_range, nsmul_one]
    exact ENat.toENNReal_coe k

-- The integral of an `ℕ∞`-valued function is the sum of the measures of its tails.
private theorem lintegral_toENNReal_eq_tsum {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (T : Ω → WithTop ℕ) (hT : ∀ n : ℕ, MeasurableSet {ω | (n : WithTop ℕ) < T ω}) :
    ∫⁻ ω, ENat.toENNReal (T ω) ∂μ = ∑' n : ℕ, μ {ω | (n : WithTop ℕ) < T ω} := by
  calc ∫⁻ ω, ENat.toENNReal (T ω) ∂μ
      = ∫⁻ ω, ∑' n : ℕ, {ω | (n : WithTop ℕ) < T ω}.indicator 1 ω ∂μ := by
        congr 1
        funext ω
        rw [toENNReal_eq_tsum]
        simp [Set.indicator_apply]
    _ = ∑' n : ℕ, ∫⁻ ω, {ω | (n : WithTop ℕ) < T ω}.indicator 1 ω ∂μ :=
        lintegral_tsum fun n => (measurable_one.indicator (hT n)).aemeasurable
    _ = ∑' n : ℕ, μ {ω | (n : WithTop ℕ) < T ω} := by
        simp_rw [lintegral_indicator_one (hT _)]

/-! ### Geometric tail -/

-- The first entry time into `A` is finite exactly when the path visits `A`.
theorem hittingAfter_coord_lt_top_iff (A : Set (Fin (M + 1))) (ω : ℕ → Fin (M + 1)) :
    hittingAfter (fun k (ω : ℕ → Fin (M + 1)) => ω k) A 0 ω < ⊤ ↔ ∃ n, ω n ∈ A := by
  rw [lt_top_iff_ne_top, Ne, hittingAfter_eq_top_iff]
  simp

private theorem tsum_ennreal_eq_zero_add (f : ℕ → ℝ≥0∞) : ∑' n, f n = f 0 + ∑' n, f (n + 1) :=
  tsum_eq_zero_add' CompleteLattice.summable

/-- **Geometric tail and finite mean of the first entry time.** Let `P` be a stochastic matrix on
the finite state space `{0, …, M}`, let `ℙ_x` be the law on path space of its Markov chain started
at `x`, let `A` be a set of states, and let `T = inf {n ≥ 0 : X_n ∈ A}` be the first entry time
into `A`, with `inf ∅ = ∞`. Suppose that `ℙ_x(T < ∞) > 0` for every state `x ∉ A`. There are an
integer `N ≥ 1` and a real `0 < δ < 1`, independent of `x`, such that
`ℙ_x(T > m N) ≤ (1 - δ)^m` for every state `x` and every integer `m ≥ 0`, and the mean `E_x T` is
finite for every state `x`.

Source's version: Durrett's Exercise 5.2.6 states the geometric tail for the first visit at a
positive time to a set with finite complement, from the states outside the set, under positive
entry probability, and his Exercise 5.2.11 uses the mean entry time. Levin and Peres prove the block
estimate and the finite mean for a visit at a positive time to one state of a finite irreducible
chain.

Source: R. Durrett, *Probability: Theory and Examples*, 5th ed. (2019), Exercises 5.2.6 and 5.2.11,
pp. 280–281 (author's PDF, 11 January 2019). These exercises treat the tail and the mean entry time.

Source: D. A. Levin and Y. Peres, with contributions by E. L. Wilmer, *Markov Chains and Mixing
Times*, 2nd ed. (2017), proof of Lemma 1.13, pp. 10–11, (1.17)–(1.18) (authors' PDF). The
block estimate here adapts their argument for a single target state. -/
theorem exists_measure_lt_hittingAfter_le_pow (P : StochasticMatrix M) (A : Set (Fin (M + 1)))
    (hA : ∀ x ∉ A, 0 < ℙ[P, x]
      {ω | hittingAfter (fun n (ω : ℕ → Fin (M + 1)) => ω n) A 0 ω < ⊤}) :
    ∃ N : ℕ, ∃ δ : ℝ, 1 ≤ N ∧ 0 < δ ∧ δ < 1 ∧
      (∀ (x : Fin (M + 1)) (m : ℕ), ℙ[P, x] {ω | ((m * N : ℕ) : WithTop ℕ) <
        hittingAfter (fun n (ω : ℕ → Fin (M + 1)) => ω n) A 0 ω} ≤
          ENNReal.ofReal ((1 - δ) ^ m)) ∧
      ∀ x : Fin (M + 1), ∫⁻ ω, ENat.toENNReal
        (hittingAfter (fun n (ω : ℕ → Fin (M + 1)) => ω n) A 0 ω) ∂ℙ[P, x] < ⊤ := by
  classical
  set q : ℕ → Fin (M + 1) → ℝ := fun n x => (ℙ[P, x] {ω | (n : WithTop ℕ) <
    hittingAfter (fun j (ω : ℕ → Fin (M + 1)) => ω j) A 0 ω}).toReal with hqdef
  have hq1 : ∀ n x, q n x ≤ 1 := fun n x =>
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact prob_le_one)
  have hqA : ∀ n, ∀ x ∈ A, q n x = 0 := fun n x hx => by
    rw [hqdef]
    dsimp only
    rw [measure_lt_hittingAfter_of_mem A P hx n, ENNReal.toReal_zero]
  have hqzero : ∀ x ∉ A, q 0 x = 1 := fun x hx => by
    rw [hqdef]
    dsimp only
    rw [measure_zero_lt_hittingAfter_of_notMem A P hx, ENNReal.toReal_one]
  have hqsucc : ∀ n, ∀ x ∉ A, q (n + 1) x = ∑ y, P.prob x y * q n y := fun n x hx => by
    rw [hqdef]
    exact measureReal_lt_hittingAfter_succ A P hx n
  have hqanti : ∀ x, Antitone fun n => q n x := by
    intro x a b hab
    rw [hqdef]
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun ω hω => ?_)
    simp only [Set.mem_ofPred_eq] at hω ⊢
    exact lt_of_le_of_lt (by exact_mod_cast hab : ((a : ℕ) : WithTop ℕ) ≤ b) hω
  -- From every state outside `A`, some horizon leaves the chain outside `A` with probability `< 1`.
  have hhor : ∀ x ∉ A, ∃ n, q n x < 1 := by
    intro x hx
    by_contra! hcon
    have hnull : ∀ n : ℕ, ℙ[P, x] {ω | (n : WithTop ℕ) <
        hittingAfter (fun j (ω : ℕ → Fin (M + 1)) => ω j) A 0 ω}ᶜ = 0 := by
      intro n
      rw [prob_compl_eq_zero_iff (measurableSet_lt_hittingAfter_coord A n)]
      exact (ENNReal.toReal_eq_one_iff _).1 (le_antisymm (hq1 n x) (hcon n))
    have hsub : {ω : ℕ → Fin (M + 1) |
        hittingAfter (fun n (ω : ℕ → Fin (M + 1)) => ω n) A 0 ω < ⊤} ⊆
        ⋃ n : ℕ, {ω | (n : WithTop ℕ) <
          hittingAfter (fun j (ω : ℕ → Fin (M + 1)) => ω j) A 0 ω}ᶜ := by
      intro ω hω
      obtain ⟨j, hj⟩ := (hittingAfter_coord_lt_top_iff A ω).1 hω
      exact Set.mem_iUnion.2 ⟨j, fun h => (lt_hittingAfter_coord_iff A ω j).1 h j le_rfl hj⟩
    exact (hA x hx).ne' (measure_mono_null hsub (measure_iUnion_null hnull))
  choose! nx hnx using hhor
  set N := (univ.sup nx) + 1 with hNdef
  have hN : 1 ≤ N := by omega
  have hqN : ∀ x, q N x < 1 := by
    intro x
    by_cases hx : x ∈ A
    · rw [hqA N x hx]
      exact zero_lt_one
    · exact lt_of_le_of_lt (hqanti x (by have := le_sup (f := nx) (mem_univ x); omega))
        (hnx x hx)
  set c := univ.sup' univ_nonempty (q N) with hcdef
  have hc : c < 1 := (Finset.sup'_lt_iff _).2 fun x _ => hqN x
  have hqc : ∀ x, q N x ≤ c := fun x => le_sup' (q N) (mem_univ x)
  set δ := min (1 - c) (1 / 2) with hδdef
  have hδpos : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδlt : δ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hcδ : c ≤ 1 - δ := by
    have := min_le_left (1 - c) (1 / 2)
    linarith
  -- One block of `N` steps multiplies the tail by at most `1 - δ`.
  have hblock : ∀ n x, q (n + N) x ≤ (1 - δ) * q n x := by
    intro n
    induction n with
    | zero =>
      intro x
      by_cases hx : x ∈ A
      · rw [hqA _ x hx, hqA _ x hx, mul_zero]
      · rw [zero_add, hqzero x hx, mul_one]
        exact (hqc x).trans hcδ
    | succ n ih =>
      intro x
      by_cases hx : x ∈ A
      · rw [hqA _ x hx, hqA _ x hx, mul_zero]
      · rw [show n + 1 + N = n + N + 1 by omega, hqsucc _ x hx, hqsucc _ x hx, Finset.mul_sum]
        refine Finset.sum_le_sum fun y _ => ?_
        calc P.prob x y * q (n + N) y ≤ P.prob x y * ((1 - δ) * q n y) :=
              mul_le_mul_of_nonneg_left (ih y) (P.nonneg x y)
          _ = (1 - δ) * (P.prob x y * q n y) := by ring
  have htail : ∀ (m : ℕ) x, q (m * N) x ≤ (1 - δ) ^ m := by
    intro m
    induction m with
    | zero => intro x; simpa using hq1 0 x
    | succ m ih =>
      intro x
      rw [show (m + 1) * N = m * N + N by ring, pow_succ']
      exact (hblock _ x).trans (mul_le_mul_of_nonneg_left (ih x) (by linarith))
  have htail' : ∀ (x : Fin (M + 1)) (m : ℕ), ℙ[P, x] {ω | ((m * N : ℕ) : WithTop ℕ) <
      hittingAfter (fun n (ω : ℕ → Fin (M + 1)) => ω n) A 0 ω} ≤
        ENNReal.ofReal ((1 - δ) ^ m) := by
    intro x m
    rw [← ENNReal.ofReal_toReal (measure_ne_top (ℙ[P, x]) _)]
    exact ENNReal.ofReal_le_ofReal (htail m x)
  refine ⟨N, δ, hN, hδpos, hδlt, htail', fun x => ?_⟩
  have : NeZero N := ⟨by omega⟩
  rw [lintegral_toENNReal_eq_tsum _ _ (measurableSet_lt_hittingAfter_coord A),
    ← (Nat.divModEquiv N).symm.tsum_eq, tsum_prod']
  have hr : ENNReal.ofReal (1 - δ) < 1 := ENNReal.ofReal_lt_one.2 (by linarith)
  calc ∑' (m : ℕ) (j : Fin N), ℙ[P, x] {ω | (((Nat.divModEquiv N).symm (m, j) : ℕ) : WithTop ℕ) <
        hittingAfter (fun n (ω : ℕ → Fin (M + 1)) => ω n) A 0 ω}
      ≤ ∑' m : ℕ, (N : ℝ≥0∞) * ENNReal.ofReal (1 - δ) ^ m := by
        refine tsum_le_tsum fun m => ?_
        rw [tsum_fintype]
        calc ∑ j : Fin N, ℙ[P, x] {ω | (((Nat.divModEquiv N).symm (m, j) : ℕ) : WithTop ℕ) <
              hittingAfter (fun n (ω : ℕ → Fin (M + 1)) => ω n) A 0 ω}
            ≤ ∑ _j : Fin N, ENNReal.ofReal (1 - δ) ^ m := by
              refine Finset.sum_le_sum fun j _ => ?_
              refine (measure_mono fun ω hω => ?_).trans ((htail' x m).trans
                (ENNReal.ofReal_pow (by linarith) m).le)
              simp only [Set.mem_ofPred_eq, Nat.divModEquiv_symm_apply] at hω ⊢
              exact lt_of_le_of_lt (by exact_mod_cast Nat.le_add_right _ _) hω
          _ = (N : ℝ≥0∞) * ENNReal.ofReal (1 - δ) ^ m := by simp
    _ = (N : ℝ≥0∞) * (1 - ENNReal.ofReal (1 - δ))⁻¹ := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    _ < ⊤ := ENNReal.mul_lt_top (by simp) (ENNReal.inv_lt_top.2 (tsub_pos_of_lt hr))

/-! ### Almost sure entry -/

-- If the chain started at `x` enters `A` with positive probability, some power of `P` has a
-- positive entry from `x` into `A`.
theorem exists_pow_pos_of_measure_hittingAfter_lt_top_pos (P : StochasticMatrix M)
    (A : Set (Fin (M + 1))) (x : Fin (M + 1))
    (h : 0 < ℙ[P, x] {ω | hittingAfter (fun n (ω : ℕ → Fin (M + 1)) => ω n) A 0 ω < ⊤}) :
    ∃ n, ∃ a ∈ A, 0 < (P.toMatrix ^ n) x a := by
  by_contra! hcon
  have hzero : ∀ n, ∀ a ∈ A, ℙ[P, x] {ω | ω n = a} = 0 := by
    intro n a ha
    have h1 := measureReal_eval_eq_matPow P n x a
    rw [StochasticMatrix.matPow_eq_pow] at h1
    have h2 : (ℙ[P, x] {ω | ω n = a}).toReal = 0 :=
      le_antisymm (h1 ▸ hcon n a ha) ENNReal.toReal_nonneg
    exact ((ENNReal.toReal_eq_zero_iff _).1 h2).resolve_right (measure_ne_top _ _)
  have hsub : {ω : ℕ → Fin (M + 1) | hittingAfter (fun n (ω : ℕ → Fin (M + 1)) => ω n) A 0 ω < ⊤}
      ⊆ ⋃ n, ⋃ a ∈ A, {ω | ω n = a} := by
    intro ω hω
    obtain ⟨j, hj⟩ := (hittingAfter_coord_lt_top_iff A ω).1 hω
    exact Set.mem_iUnion.2 ⟨j, Set.mem_iUnion₂.2 ⟨ω j, hj, rfl⟩⟩
  exact h.ne' (measure_mono_null hsub (measure_iUnion_null fun n =>
    (measure_biUnion_null_iff (Set.to_countable A)).2 fun a ha => hzero n a ha))

-- If the chain enters `A` with positive probability from every state outside `A`, it enters `A`
-- almost surely from every state.
theorem ae_hittingAfter_lt_top (P : StochasticMatrix M) (A : Set (Fin (M + 1)))
    (hA : ∀ x ∉ A, 0 < ℙ[P, x]
      {ω | hittingAfter (fun n (ω : ℕ → Fin (M + 1)) => ω n) A 0 ω < ⊤}) (x : Fin (M + 1)) :
    ∀ᵐ ω ∂ℙ[P, x], hittingAfter (fun n (ω : ℕ → Fin (M + 1)) => ω n) A 0 ω < ⊤ := by
  obtain ⟨N, δ, -, -, -, -, hmean⟩ := exists_measure_lt_hittingAfter_le_pow P A hA
  have hmeas : Measurable fun ω : ℕ → Fin (M + 1) =>
      ENat.toENNReal (hittingAfter (fun n (ω : ℕ → Fin (M + 1)) => ω n) A 0 ω) := by
    have h : (fun ω : ℕ → Fin (M + 1) =>
        ENat.toENNReal (hittingAfter (fun n (ω : ℕ → Fin (M + 1)) => ω n) A 0 ω)) =
        fun ω => ∑' n : ℕ, {ω : ℕ → Fin (M + 1) | (n : WithTop ℕ) <
          hittingAfter (fun j (ω : ℕ → Fin (M + 1)) => ω j) A 0 ω}.indicator 1 ω := by
      funext ω
      rw [toENNReal_eq_tsum]
      simp [Set.indicator_apply]
    rw [h]
    exact Measurable.tsum fun n =>
      measurable_one.indicator (measurableSet_lt_hittingAfter_coord A n)
  filter_upwards [ae_lt_top hmeas (hmean x).ne] with ω hω
  exact ENat.toENNReal_lt_top.1 hω

-- Almost sure entry, as a probability.
private theorem measure_hittingAfter_lt_top_eq_one (P : StochasticMatrix M)
    (A : Set (Fin (M + 1))) {x : Fin (M + 1)}
    (hT : ∀ᵐ ω ∂ℙ[P, x], hittingAfter (fun n (ω : ℕ → Fin (M + 1)) => ω n) A 0 ω < ⊤) :
    ℙ[P, x] {ω | hittingAfter (fun n (ω : ℕ → Fin (M + 1)) => ω n) A 0 ω < ⊤} = 1 := by
  rw [← measure_univ (μ := ℙ[P, x])]
  exact measure_congr ((ae_eq_univ).2 (ae_iff.1 hT))

/-! ### The Dirichlet equation -/

-- The probability that the first state visited in `A` lies in `B`, as an event.
private theorem mem_hittingAfter_mem_iff (A B : Set (Fin (M + 1))) (hBA : B ⊆ A)
    (ω : ℕ → Fin (M + 1)) :
    (∃ n : ℕ, hittingAfter (fun k (ω : ℕ → Fin (M + 1)) => ω k) A 0 ω = n ∧ ω n ∈ B) ↔
      ∃ n : ℕ, (∀ k < n, ω k ∉ A) ∧ ω n ∈ B := by
  simp only [hittingAfter_coord_eq_coe_iff]
  constructor
  · rintro ⟨n, ⟨-, h⟩, hB⟩
    exact ⟨n, h, hB⟩
  · rintro ⟨n, h, hB⟩
    exact ⟨n, ⟨hBA hB, h⟩, hB⟩

private theorem measurableSet_hittingAfter_mem (A B : Set (Fin (M + 1))) (hBA : B ⊆ A) :
    MeasurableSet {ω : ℕ → Fin (M + 1) |
      ∃ n : ℕ, hittingAfter (fun k (ω : ℕ → Fin (M + 1)) => ω k) A 0 ω = n ∧ ω n ∈ B} := by
  have h : {ω : ℕ → Fin (M + 1) |
      ∃ n : ℕ, hittingAfter (fun k (ω : ℕ → Fin (M + 1)) => ω k) A 0 ω = n ∧ ω n ∈ B} =
      ⋃ n, ((⋂ k, ⋂ (_ : k < n), (fun ω : ℕ → Fin (M + 1) => ω k) ⁻¹' Aᶜ) ∩
        (fun ω : ℕ → Fin (M + 1) => ω n) ⁻¹' B) := by
    ext ω
    rw [Set.mem_ofPred_eq, mem_hittingAfter_mem_iff A B hBA]
    simp
  rw [h]
  exact MeasurableSet.iUnion fun n => (MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
    measurable_pi_apply k (Set.toFinite _).measurableSet).inter
      (measurable_pi_apply n (Set.toFinite _).measurableSet)

private theorem hittingAfter_mem_shift_iff (A B : Set (Fin (M + 1))) (hBA : B ⊆ A)
    (ω : ℕ → Fin (M + 1)) (h0 : ω 0 ∉ A) :
    (∃ n : ℕ, hittingAfter (fun k (ω : ℕ → Fin (M + 1)) => ω k) A 0 ω = n ∧ ω n ∈ B) ↔
      ∃ n : ℕ, hittingAfter (fun k (ω : ℕ → Fin (M + 1)) => ω k) A 0 (shiftPath 1 ω) = n ∧
        shiftPath 1 ω n ∈ B := by
  rw [mem_hittingAfter_mem_iff A B hBA, mem_hittingAfter_mem_iff A B hBA]
  simp only [shiftPath]
  constructor
  · rintro ⟨n, h, hB⟩
    rcases n with _ | m
    · exact absurd (hBA hB) h0
    · refine ⟨m, fun k hk => h (1 + k) (by omega), ?_⟩
      rwa [Nat.add_comm 1 m]
  · rintro ⟨m, h, hB⟩
    refine ⟨m + 1, fun k hk => ?_, by rwa [Nat.add_comm 1 m] at hB⟩
    rcases k with _ | k
    · exact h0
    · have := h k (by omega)
      rwa [Nat.add_comm 1 k] at this

private theorem toMatrix_mem_rowStochastic (P : StochasticMatrix M) :
    P.toMatrix ∈ Matrix.rowStochastic ℝ (Fin (M + 1)) :=
  Matrix.mem_rowStochastic_iff_sum.2 ⟨P.nonneg, P.row_sum⟩

private theorem exists_pow_pos_of_ae (P : StochasticMatrix M) (A : Set (Fin (M + 1)))
    (hT : ∀ x, ∀ᵐ ω ∂ℙ[P, x], hittingAfter (fun n (ω : ℕ → Fin (M + 1)) => ω n) A 0 ω < ⊤) :
    ∀ x ∉ A, ∃ n, ∃ a ∈ A, 0 < (P.toMatrix ^ n) x a := by
  intro x _
  refine exists_pow_pos_of_measure_hittingAfter_lt_top_pos P A x ?_
  rw [measure_hittingAfter_lt_top_eq_one P A (hT x)]
  exact zero_lt_one

/-- **Dirichlet equation for absorption probabilities.** Let `P` be a stochastic matrix on the
finite state space `{0, …, M}`, let `ℙ_x` be the law on path space of its Markov chain started at
`x`, let `A` be a set of states, and let `T = inf {n ≥ 0 : X_n ∈ A}` be the first entry time into
`A`, with `inf ∅ = ∞`. Suppose that `T` is finite `ℙ_x`-almost surely for every state `x`. For
every set `B ⊆ A`, the probability `h(x) = ℙ_x(X_T ∈ B)` that the first state visited in `A` lies
in `B` satisfies `h(x) = ∑_y P(x, y) h(y)` for every `x ∉ A` and `h(a) = 1_B(a)` for every
`a ∈ A`, and it is the only real function on the states with these two properties.

Source's version: Durrett asks, as an exercise, for the equation and the uniqueness of the
probability of visiting one set before another disjoint set, when the complement of their union is
finite and the chain reaches the union with positive probability from every state outside it; the
two sets `B` and `A \ B` give the probability `h`.

Source: R. Durrett, *Probability: Theory and Examples*, 5th ed. (2019) (the version read: the
author's PDF of 11 January 2019), Exercise 5.2.7. -/
theorem measure_hittingAfter_mem_unique (P : StochasticMatrix M) (A B : Set (Fin (M + 1)))
    (hBA : B ⊆ A)
    (hT : ∀ x, ∀ᵐ ω ∂ℙ[P, x], hittingAfter (fun n (ω : ℕ → Fin (M + 1)) => ω n) A 0 ω < ⊤) :
    let h : Fin (M + 1) → ℝ := fun x => (ℙ[P, x] {ω |
      ∃ n : ℕ, hittingAfter (fun k (ω : ℕ → Fin (M + 1)) => ω k) A 0 ω = n ∧ ω n ∈ B}).toReal
    (∀ x ∉ A, h x = ∑ y, P.prob x y * h y) ∧ (∀ a ∈ A, h a = B.indicator 1 a) ∧
      ∀ g : Fin (M + 1) → ℝ, (∀ x ∉ A, g x = ∑ y, P.prob x y * g y) →
        (∀ a ∈ A, g a = B.indicator 1 a) → g = h := by
  intro h
  have hint : ∀ x ∉ A, h x = ∑ y, P.prob x y * h y := by
    intro x hx
    have hE : ∀ ω : ℕ → Fin (M + 1), ω 0 = x → (ω ∈ {ω : ℕ → Fin (M + 1) | ∃ n : ℕ,
        hittingAfter (fun k (ω : ℕ → Fin (M + 1)) => ω k) A 0 ω = n ∧ ω n ∈ B} ↔
        ω ∈ shiftPath 1 ⁻¹' {ω : ℕ → Fin (M + 1) | ∃ n : ℕ,
          hittingAfter (fun k (ω : ℕ → Fin (M + 1)) => ω k) A 0 ω = n ∧ ω n ∈ B}) :=
      fun ω hω => hittingAfter_mem_shift_iff A B hBA ω (by rw [hω]; exact hx)
    simp only [h]
    rw [measure_congr_of_eval_zero P x hE,
      measureReal_preimage_shiftPath_one P x (measurableSet_hittingAfter_mem A B hBA)]
  have hbdry : ∀ a ∈ A, h a = B.indicator 1 a := by
    intro a ha
    have h0 : ∀ ω : ℕ → Fin (M + 1), ω 0 = a →
        hittingAfter (fun k (ω : ℕ → Fin (M + 1)) => ω k) A 0 ω = ((0 : ℕ) : WithTop ℕ) :=
      fun ω hω => (hittingAfter_coord_eq_coe_iff A ω 0).2
        ⟨by rw [hω]; exact ha, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
    simp only [h]
    by_cases haB : a ∈ B
    · have hE : ∀ ω : ℕ → Fin (M + 1), ω 0 = a → (ω ∈ {ω : ℕ → Fin (M + 1) | ∃ n : ℕ,
          hittingAfter (fun k (ω : ℕ → Fin (M + 1)) => ω k) A 0 ω = n ∧ ω n ∈ B} ↔
          ω ∈ (Set.univ : Set (ℕ → Fin (M + 1)))) :=
        fun ω hω => ⟨fun _ => Set.mem_univ ω, fun _ => ⟨0, h0 ω hω, by rw [hω]; exact haB⟩⟩
      rw [measure_congr_of_eval_zero P a hE, measure_univ, Set.indicator_of_mem haB]
      simp
    · have hE : ∀ ω : ℕ → Fin (M + 1), ω 0 = a → (ω ∈ {ω : ℕ → Fin (M + 1) | ∃ n : ℕ,
          hittingAfter (fun k (ω : ℕ → Fin (M + 1)) => ω k) A 0 ω = n ∧ ω n ∈ B} ↔
          ω ∈ (∅ : Set (ℕ → Fin (M + 1)))) := by
        intro ω hω
        constructor
        · rintro ⟨n, hn, hB⟩
          have hn0 : n = 0 := by
            have := hn.symm.trans (h0 ω hω)
            exact_mod_cast this
          subst hn0
          exact haB (by rw [← hω]; exact hB)
        · intro hω'
          exact hω'.elim
      rw [measure_congr_of_eval_zero P a hE, measure_empty, Set.indicator_of_notMem haB]
      simp
  refine ⟨hint, hbdry, fun g hg hgA => funext fun x => ?_⟩
  exact Matrix.eq_of_harmonic (toMatrix_mem_rowStochastic P) (exists_pow_pos_of_ae P A hT) hg hint
    (fun b hb => by rw [hgA b hb, hbdry b hb]) x

/-! ### The Poisson equation -/

/-- **Poisson equation for the mean absorption time.** Let `P` be a stochastic matrix on the finite
state space `{0, …, M}`, let `ℙ_x` and `E_x` be the law on path space and the expectation of its
Markov chain started at `x`, let `A` be a set of states, and let `T = inf {n ≥ 0 : X_n ∈ A}` be the
first entry time into `A`, with `inf ∅ = ∞`. Suppose that `T` is finite `ℙ_x`-almost surely for
every state `x`. Then the mean `k(x) = E_x T` is finite for every state `x`, satisfies
`k(x) = 1 + ∑_y P(x, y) k(y)` for every `x ∉ A` and `k(a) = 0` for every `a ∈ A`, and it is the
only real function on the states with these two properties.

Source's version: Durrett asks, as an exercise, for the equation for the mean entry time and for
uniqueness with zero boundary values, when the complement of `A` is finite and the chain enters `A`
with positive probability from every state outside `A`.

Source: R. Durrett, *Probability: Theory and Examples*, 5th ed. (2019) (the version read: the
author's PDF of 11 January 2019), Exercise 5.2.11. -/
theorem lintegral_hittingAfter_unique (P : StochasticMatrix M) (A : Set (Fin (M + 1)))
    (hT : ∀ x, ∀ᵐ ω ∂ℙ[P, x], hittingAfter (fun n (ω : ℕ → Fin (M + 1)) => ω n) A 0 ω < ⊤) :
    let k : Fin (M + 1) → ℝ := fun x => (∫⁻ ω, ENat.toENNReal
      (hittingAfter (fun n (ω : ℕ → Fin (M + 1)) => ω n) A 0 ω) ∂ℙ[P, x]).toReal
    (∀ x, ∫⁻ ω, ENat.toENNReal
      (hittingAfter (fun n (ω : ℕ → Fin (M + 1)) => ω n) A 0 ω) ∂ℙ[P, x] < ⊤) ∧
      (∀ x ∉ A, k x = 1 + ∑ y, P.prob x y * k y) ∧ (∀ a ∈ A, k a = 0) ∧
      ∀ u : Fin (M + 1) → ℝ, (∀ x ∉ A, u x = 1 + ∑ y, P.prob x y * u y) →
        (∀ a ∈ A, u a = 0) → u = k := by
  intro k
  have hpos : ∀ x ∉ A, 0 < ℙ[P, x]
      {ω | hittingAfter (fun n (ω : ℕ → Fin (M + 1)) => ω n) A 0 ω < ⊤} := fun x _ => by
    rw [measure_hittingAfter_lt_top_eq_one P A (hT x)]
    exact zero_lt_one
  obtain ⟨N, δ, -, -, -, -, hfin⟩ := exists_measure_lt_hittingAfter_le_pow P A hpos
  -- The tail probabilities in `ℝ≥0∞`.
  have hsucc : ∀ x ∉ A, ∀ n : ℕ, ℙ[P, x] {ω | ((n + 1 : ℕ) : WithTop ℕ) <
      hittingAfter (fun j (ω : ℕ → Fin (M + 1)) => ω j) A 0 ω} =
      ∑ y, ENNReal.ofReal (P.prob x y) * ℙ[P, y] {ω | (n : WithTop ℕ) <
        hittingAfter (fun j (ω : ℕ → Fin (M + 1)) => ω j) A 0 ω} := by
    intro x hx n
    rw [← ENNReal.ofReal_toReal (measure_ne_top (ℙ[P, x]) _),
      measureReal_lt_hittingAfter_succ A P hx n,
      ENNReal.ofReal_sum_of_nonneg fun y _ => mul_nonneg (P.nonneg x y) ENNReal.toReal_nonneg]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [ENNReal.ofReal_mul (P.nonneg x y), ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hKsum : ∀ x, ∫⁻ ω, ENat.toENNReal
      (hittingAfter (fun n (ω : ℕ → Fin (M + 1)) => ω n) A 0 ω) ∂ℙ[P, x] =
      ∑' n : ℕ, ℙ[P, x] {ω | (n : WithTop ℕ) <
        hittingAfter (fun j (ω : ℕ → Fin (M + 1)) => ω j) A 0 ω} := fun x =>
    lintegral_toENNReal_eq_tsum _ _ (measurableSet_lt_hittingAfter_coord A)
  have hKeq : ∀ x ∉ A, ∫⁻ ω, ENat.toENNReal
      (hittingAfter (fun n (ω : ℕ → Fin (M + 1)) => ω n) A 0 ω) ∂ℙ[P, x] =
      1 + ∑ y, ENNReal.ofReal (P.prob x y) * ∫⁻ ω, ENat.toENNReal
        (hittingAfter (fun n (ω : ℕ → Fin (M + 1)) => ω n) A 0 ω) ∂ℙ[P, y] := by
    intro x hx
    rw [hKsum x, tsum_ennreal_eq_zero_add, measure_zero_lt_hittingAfter_of_notMem A P hx]
    congr 1
    simp_rw [hsucc x hx, hKsum]
    rw [Summable.tsum_finsetSum fun y _ => CompleteLattice.summable]
    exact Finset.sum_congr rfl fun y _ => ENNReal.tsum_mul_left
  have hKA : ∀ a ∈ A, ∫⁻ ω, ENat.toENNReal
      (hittingAfter (fun n (ω : ℕ → Fin (M + 1)) => ω n) A 0 ω) ∂ℙ[P, a] = 0 := by
    intro a ha
    rw [hKsum a]
    simp [measure_lt_hittingAfter_of_mem A P ha]
  have hint : ∀ x ∉ A, k x = 1 + ∑ y, P.prob x y * k y := by
    intro x hx
    simp only [k]
    rw [hKeq x hx, ENNReal.toReal_add ENNReal.one_ne_top
      (ENNReal.sum_ne_top.2 fun y _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin y).ne),
      ENNReal.toReal_one, ENNReal.toReal_sum fun y _ =>
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin y).ne]
    refine congrArg _ (Finset.sum_congr rfl fun y _ => ?_)
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (P.nonneg x y)]
  have hbdry : ∀ a ∈ A, k a = 0 := by
    intro a ha
    simp only [k]
    rw [hKA a ha, ENNReal.toReal_zero]
  refine ⟨hfin, hint, hbdry, fun u hu huA => funext fun x => ?_⟩
  have hd := Matrix.eq_of_harmonic (toMatrix_mem_rowStochastic P) (exists_pow_pos_of_ae P A hT)
    (f := fun y => u y - k y) (g := fun _ => 0)
    (fun y hy => by
      simp only [mul_sub, Finset.sum_sub_distrib]
      change u y - k y = ∑ z, P.prob y z * u z - ∑ z, P.prob y z * k z
      rw [hu y hy, hint y hy]
      ring)
    (fun y _ => by simp)
    (fun b hb => by simp [huA b hb, hbdry b hb]) x
  have hd' : u x - k x = 0 := hd
  linarith

end MathlibExt.Probability.FiniteMarkovChain
