/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.SecretaryWithAdvice
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Independence.Basic

/-!
# The factor-revealing linear program for secretaries with advice

For the secretary problem with advice of `MathlibExt.Probability.SecretaryWithAdvice`: the
best-so-far and overall-best events of an arrival, the Non-Filtering and History-Irrelevance
properties of a law of ranks and signals, the coefficients, feasible points and objective of the
factor-revealing linear program of Dütting, Lattanzi, Paes Leme and Vassilvitskii, and memoryless
policies. With one candidate and a signal uniform on $[0, 1]$, the optimal win probability is $1$
while every objective coefficient is $0$ (`secretaryWithAdvice_one_uniform_signal`).

Positions are numbered from `0`: position `i : Fin n` is position `i + 1` of the source. Conditional
laws are `ProbabilityTheory.cond`, the zero measure when the conditioning event has measure $0$ or
$\infty$.

## References

* [Paul Dütting, Silvio Lattanzi, Renato Paes Leme and Sergei Vassilvitskii, *Secretaries with
  Advice*, EC (2021); Mathematics of Operations Research 49(2) (2024), arXiv:2011.06726
  (Section 1.1, Figure 1, Definitions 6 and 7, the paragraph before
  Theorem 8)][dutting2020secretaries]
-/

@[expose] public section

namespace MathlibExt.Probability.SecretaryAdviceLP

open MathlibExt.Probability.SecretaryWithAdvice
open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- **Best so far.** In an arrival `x`, write $r_j$ for the rank of the candidate at position $j$
(`x.1 j`). The candidate at position $i$ is best so far, the event $T_i$, when $r_j \le r_i$ for
every position $j \le i$.

Source: [Paul Dütting, Silvio Lattanzi, Renato Paes Leme and Sergei Vassilvitskii, *Secretaries
with Advice*, EC (2021); Mathematics of Operations Research 49(2) (2024),
arXiv:2011.06726][dutting2020secretaries]. -/
def IsBestSoFar {n : ℕ} {S : Type*} (i : Fin n) (x : Arrival n S) : Prop :=
  ∀ j ≤ i, x.1 j ≤ x.1 i

/-- **Overall best.** In an arrival `x`, write $r_j$ for the rank of the candidate at position $j$
(`x.1 j`). The candidate at position $i$ is the overall best when $r_j \le r_i$ for every position
$j$.

Source: [Paul Dütting, Silvio Lattanzi, Renato Paes Leme and Sergei Vassilvitskii, *Secretaries
with Advice*, EC (2021); Mathematics of Operations Research 49(2) (2024),
arXiv:2011.06726][dutting2020secretaries]. -/
def IsOverallBest {n : ℕ} {S : Type*} (i : Fin n) (x : Arrival n S) : Prop :=
  ∀ j, x.1 j ≤ x.1 i

/-- **Non-Filtering.** A measure $\mu$ on arrivals, the law of ranks and signals, is non-filtering
when, for all positions $j < i$ and all signals $s'$ and $s$, under $\mu$ conditioned on the event
that the candidate at position $j$ is best so far with signal $s'$, the history at time $j$
(`history j`: the signals and the pairwise rank comparisons of the candidates at positions
$0, \dots, j$) is independent of the event that the candidate at position $i$ is best so far with
signal $s$. Conditioning (`ProbabilityTheory.cond`) on an event of measure $0$ or $\infty$ gives
the zero measure, under which the independence holds.

Source: [Paul Dütting, Silvio Lattanzi, Renato Paes Leme and Sergei Vassilvitskii, *Secretaries
with Advice*, EC (2021); Mathematics of Operations Research 49(2) (2024), arXiv:2011.06726
(Definition 6)][dutting2020secretaries]. -/
def NonFiltering {n : ℕ} {S : Type*} [MeasurableSpace S] (μ : Measure (Arrival n S)) : Prop :=
  ∀ j i : Fin n, j < i → ∀ s' s : S,
    IndepFun (history j) (fun x ↦ IsBestSoFar i x ∧ x.2 i = s)
      μ[|{x | IsBestSoFar j x ∧ x.2 j = s'}]

/-- **History-Irrelevance.** A measure $\mu$ on arrivals, the law of ranks and signals, is
history-irrelevant when, for every position $i$ and every signal $s$, under $\mu$ conditioned on
the event that the candidate at position $i$ is best so far with signal $s$, the history at time
$i$ (`history i`: the signals and the pairwise rank comparisons of the candidates at positions
$0, \dots, i$) is independent of the event that the candidate at position $i$ is the overall best.
Conditioning (`ProbabilityTheory.cond`) on an event of measure $0$ or $\infty$ gives the zero
measure, under which the independence holds.

Source: [Paul Dütting, Silvio Lattanzi, Renato Paes Leme and Sergei Vassilvitskii, *Secretaries
with Advice*, EC (2021); Mathematics of Operations Research 49(2) (2024), arXiv:2011.06726
(Definition 7)][dutting2020secretaries]. -/
def HistoryIrrelevant {n : ℕ} {S : Type*} [MeasurableSpace S]
    (μ : Measure (Arrival n S)) : Prop :=
  ∀ (i : Fin n) (s : S),
    IndepFun (history i) (IsOverallBest i) μ[|{x | IsBestSoFar i x ∧ x.2 i = s}]

/-- **Objective coefficients of the factor-revealing linear program.** For a measure $\mu$ on
arrivals, a position $i$ and a signal $s$, the coefficient $a(i, s)$ is the real-valued measure
(`Measure.real`) under $\mu$ of the event that the candidate at position $i$ is the overall best
and has signal $s$: for a probability law $\mu$ of ranks and signals, the probability of that
event.

Source: [Paul Dütting, Silvio Lattanzi, Renato Paes Leme and Sergei Vassilvitskii, *Secretaries
with Advice*, EC (2021); Mathematics of Operations Research 49(2) (2024), arXiv:2011.06726
(Figure 1)][dutting2020secretaries]. -/
noncomputable def objectiveCoeff {n : ℕ} {S : Type*} [MeasurableSpace S]
    (μ : Measure (Arrival n S)) (i : Fin n) (s : S) : ℝ :=
  μ.real {x | IsOverallBest i x ∧ x.2 i = s}

/-- **Constraint coefficients of the factor-revealing linear program.** For a measure $\mu$ on
arrivals, positions $i$ and $j$ and signals $s$ and $s'$, the coefficient $c(i, s, j, s')$ is the
real-valued measure, under $\mu$ conditioned (`ProbabilityTheory.cond`) on the event that the
candidate at position $i$ is best so far with signal $s$, of the event that the candidate at
position $j$ is best so far with signal $s'$: for a probability law $\mu$ of ranks and signals, the
conditional probability of the second event given the first. It is $0$ when the conditioning event
has measure $0$ or $\infty$. `IsFeasible` uses it only for $j < i$.

Source: [Paul Dütting, Silvio Lattanzi, Renato Paes Leme and Sergei Vassilvitskii, *Secretaries
with Advice*, EC (2021); Mathematics of Operations Research 49(2) (2024), arXiv:2011.06726
(Figure 1)][dutting2020secretaries]. -/
noncomputable def constraintCoeff {n : ℕ} {S : Type*} [MeasurableSpace S]
    (μ : Measure (Arrival n S)) (i : Fin n) (s : S) (j : Fin n) (s' : S) : ℝ :=
  μ[|{x | IsBestSoFar i x ∧ x.2 i = s}].real {x | IsBestSoFar j x ∧ x.2 j = s'}

/-- **Feasible points of the factor-revealing linear program.** For a measure $\mu$ on arrivals with
a finite signal space, a real vector $z$ indexed by positions and signals is feasible when
$0 \le z(i, s) \le 1 - \sum_{j < i} \sum_{s'} c(i, s, j, s')\, z(j, s')$ for every position $i$
and every signal $s$, where $c$ is given by `constraintCoeff`.

Source: [Paul Dütting, Silvio Lattanzi, Renato Paes Leme and Sergei Vassilvitskii, *Secretaries
with Advice*, EC (2021); Mathematics of Operations Research 49(2) (2024), arXiv:2011.06726
(Figure 1)][dutting2020secretaries]. -/
def IsFeasible {n : ℕ} {S : Type*} [Fintype S] [MeasurableSpace S]
    (μ : Measure (Arrival n S)) (z : Fin n → S → ℝ) : Prop :=
  ∀ i s, 0 ≤ z i s ∧ z i s ≤ 1 - ∑ j ∈ Finset.Iio i, ∑ s', constraintCoeff μ i s j s' * z j s'

/-- **Objective of the factor-revealing linear program.** For a measure $\mu$ on arrivals with a
finite signal space, the objective value of a real vector $z$ indexed by positions and signals is
$\sum_i \sum_s a(i, s)\, z(i, s)$, where $a$ is given by `objectiveCoeff`.

Source: [Paul Dütting, Silvio Lattanzi, Renato Paes Leme and Sergei Vassilvitskii, *Secretaries
with Advice*, EC (2021); Mathematics of Operations Research 49(2) (2024), arXiv:2011.06726
(Figure 1)][dutting2020secretaries]. -/
noncomputable def objective {n : ℕ} {S : Type*} [Fintype S] [MeasurableSpace S]
    (μ : Measure (Arrival n S)) (z : Fin n → S → ℝ) : ℝ :=
  ∑ i, ∑ s, objectiveCoeff μ i s * z i s

/-- **Memoryless policies.** A policy $\tau$, with a measure $\nu$ on its random seeds, is
memoryless when, for every arrival and every seed, it hires only a candidate that is best so far,
and there are numbers $q(i, s) \in [0, 1]$, one for each position $i$ and signal $s$, such that for
every arrival $x$ and every position $i$ whose candidate is best so far in $x$, the $\nu$-measure
of the seeds with which $\tau$ hires at $i$ is $q(i, s_i)$ times the $\nu$-measure of the seeds
with which $\tau$ hires at no position before $i$, where $s_i$ is the signal at position $i$ in
$x$. For a probability law $\nu$, these are the probabilities of hiring at $i$ and of hiring at no
position before $i$.

In the source, a memoryless policy stops at position $i$ with a probability that depends only on
$s_i$ and on whether the candidate at position $i$ is best so far; the requirement that it hire
only candidates that are best so far is added here.

Source: [Paul Dütting, Silvio Lattanzi, Renato Paes Leme and Sergei Vassilvitskii, *Secretaries
with Advice*, EC (2021); Mathematics of Operations Research 49(2) (2024), arXiv:2011.06726
(the paragraph before Theorem 8)][dutting2020secretaries]. -/
def IsMemoryless {n : ℕ} {S R : Type*} [MeasurableSpace R] (ν : Measure R)
    (τ : Arrival n S × R → Option (Fin n)) : Prop :=
  (∀ x r i, τ (x, r) = some i → IsBestSoFar i x) ∧
    ∃ q : Fin n → S → ℝ≥0∞, (∀ i s, q i s ≤ 1) ∧
      ∀ x i, IsBestSoFar i x →
        ν {r | τ (x, r) = some i} = q i (x.2 i) * ν {r | ∀ j < i, τ (x, r) ≠ some j}

/-- **One candidate with a uniform signal wins surely, yet every objective coefficient is zero.**
Let $\mu$ be a probability law of the rank and signal of a single candidate whose signal, in
$[0, 1]$, has the uniform law, and let $\nu$ be a probability law of the policies' random seed, on
any measurable space. Then the optimal win probability `secretaryWithAdvice` is $1$, yet for every
signal $s$ the objective coefficient $a(0, s)$ (`objectiveCoeff`), the probability that the
candidate is the overall best and has signal $s$, is $0$. Position $0$ here is position $1$ when
positions are numbered from $1$. The source does not state this example; it is derived here.

Source: [Paul Dütting, Silvio Lattanzi, Renato Paes Leme and Sergei Vassilvitskii, *Secretaries
with Advice*, EC (2021); Mathematics of Operations Research 49(2) (2024), arXiv:2011.06726
(Section 1.1 (signal space))][dutting2020secretaries]. -/
theorem secretaryWithAdvice_one_uniform_signal {R : Type*} [MeasurableSpace R]
    (μ : Measure (Arrival 1 unitInterval)) [IsProbabilityMeasure μ]
    (ν : Measure R) [IsProbabilityMeasure ν]
    (hμ : μ.map (fun x ↦ x.2 0) = volume) :
    (secretaryWithAdvice Nat.one_pos μ ν).val = 1 ∧
      ∀ s : unitInterval, objectiveCoeff μ 0 s = 0 := by
  refine ⟨?_, fun s ↦ ?_⟩
  · -- Hiring the only candidate is admissible and wins surely.
    have hadm : Admissible (fun _ : Arrival 1 unitInterval × R ↦ some (0 : Fin 1)) := by
      intro i
      obtain rfl : i = 0 := Subsingleton.elim i 0
      simp only [Set.ofPred_true]
      exact MeasurableSet.univ
    have hwin : winProbability μ ν (fun _ ↦ some 0) = 1 := by
      have hset : {z : Arrival 1 unitInterval × R |
          ∃ i : Fin 1, some 0 = some i ∧ ∀ j : Fin 1, z.1.1 j ≤ z.1.1 i} = Set.univ :=
        Set.eq_univ_of_forall fun z ↦ ⟨0, rfl, fun j ↦ by rw [Subsingleton.elim j 0]⟩
      rw [winProbability, hset, measure_univ]
    refine (secretaryWithAdvice Nat.one_pos μ ν).2.unique (IsGreatest.isLUB ⟨⟨⟨_, hadm⟩, hwin⟩, ?_⟩)
    rintro _ ⟨τ, rfl⟩
    exact prob_le_one
  · -- The signal has no atoms.
    have hm : Measurable (fun x : Arrival 1 unitInterval ↦ x.2 0) :=
      (measurable_pi_apply 0).comp measurable_snd
    have hnull : μ ((fun x : Arrival 1 unitInterval ↦ x.2 0) ⁻¹' {s}) = 0 := by
      rw [← Measure.map_apply hm (measurableSet_singleton s), hμ, measure_singleton]
    have hsub : {x : Arrival 1 unitInterval | IsOverallBest 0 x ∧ x.2 0 = s} ⊆
        (fun x ↦ x.2 0) ⁻¹' {s} := fun x hx ↦ hx.2
    rw [objectiveCoeff, Measure.real, measure_mono_null hsub hnull, ENNReal.toReal_zero]

end MathlibExt.Probability.SecretaryAdviceLP
