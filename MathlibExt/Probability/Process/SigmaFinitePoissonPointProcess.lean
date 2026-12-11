/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Measure.Dirac.Def
public import MathlibExt.Probability.Process.PoissonProcess

/-!
# Poisson point processes with σ-finite intensity

A Poisson point process of intensity $\nu$ on a measurable space $S$ is a family of random
counting measures $N_t$, $t \ge 0$, on $S$ whose count processes $(N_t(B))_{t \ge 0}$ are
independent over pairwise disjoint sets and are Poisson processes of rate $\nu(B)$ for the sets
of finite intensity. This is the temporal notion of Eberle's lecture notes. A Poisson random
measure is instead a single random counting measure; its law for a finite intensity is
`MathlibExt.Probability.PoissonPointProcess.poissonPointProcess`.

## Main definitions

* `ProbabilityTheory.IsPoissonPointProcess N ν P`: `N` is a Poisson point process of intensity
  `ν` under `P`.

## References

* A. Eberle, *Stochastic Analysis*, lecture notes, University of Bonn, version of
  November 1, 2019, §2.1, Definition 2.1.
-/

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal

namespace ProbabilityTheory

variable {Ω S : Type*} {mΩ : MeasurableSpace Ω} {mS : MeasurableSpace S}

/-- **Poisson point process with σ-finite intensity.** Let $\nu$ be a σ-finite measure on a
measurable space $S$ and $P$ a probability measure on $\Omega$. A family of measures $N_t(\omega)$
on $S$, for times $t \ge 0$ and outcomes $\omega$, is a Poisson point process of intensity
$\nu$ under $P$ if:

* for every $t$ and every measurable $B$, the count $\omega \mapsto N_t(\omega)(B)$ is a random
  variable;
* for every $t$ and $\omega$, $N_t(\omega)$ is a counting measure: a sum
  $\sum_i \delta_{y_i}$ of Dirac masses along a finite or countable family of points
  $y_i \in S$, repetitions allowed, so that its values lie in $\{0, 1, 2, \dots, \infty\}$;
* for pairwise disjoint measurable sets $B_1, \dots, B_n$, the count processes
  $(N_t(B_1))_{t \ge 0}, \dots, (N_t(B_n))_{t \ge 0}$ are independent, as random elements of
  the space of paths $[0, \infty) \to [0, \infty]$ with the product σ-algebra;
* for every measurable $B$ with $\nu(B) < \infty$, the counts $N_t(\omega)(B)$ are the values
  of a natural-number-valued Poisson process of rate $\nu(B)$ (`IsPoissonProcess`), so they
  are finite.

Sets of infinite intensity satisfy only the first three conditions. The definition takes $\nu$
σ-finite and $P$ a probability measure, as the source does (`_hν` and `_hP`); the four
conditions do not use these hypotheses.

Source: A. Eberle, *Stochastic Analysis*, lecture notes, University of Bonn, version of
November 1, 2019,
<https://wt.iam.uni-bonn.de/fileadmin/WT/Inhalt/people/Andreas_Eberle/StoAn_19/StochasticAnalysis2019.pdf>,
§2.1: the set $M_c^+(S)$ of counting measures, and Definition 2.1 (Poisson point processes). -/
structure IsPoissonPointProcess (N : ℝ≥0 → Ω → Measure S) (ν : Measure S) [_hν : SigmaFinite ν]
    (P : Measure Ω) [_hP : IsProbabilityMeasure P] : Prop where
  /-- Each count of a measurable set is a random variable. -/
  measurable : ∀ t B, MeasurableSet B → Measurable fun ω ↦ N t ω B
  /-- Each `N t ω` is a sum of Dirac masses along a finite or countable family of points. -/
  counting : ∀ t ω, ∃ (ι : Type) (_ : Countable ι) (y : ι → S),
    N t ω = Measure.sum fun i ↦ Measure.dirac (y i)
  /-- The count processes of pairwise disjoint measurable sets are independent. -/
  indep : ∀ (n : ℕ) (B : Fin n → Set S), (∀ i, MeasurableSet (B i)) →
    Pairwise (Function.onFun Disjoint B) → iIndepFun (fun i ω t ↦ N t ω (B i)) P
  /-- The counts of a measurable set of finite intensity form a Poisson process of rate
  `ν B`. -/
  poisson : ∀ B, MeasurableSet B → ν B < ∞ →
    ∃ M : ℝ≥0 → Ω → ℕ, (∀ t ω, N t ω B = M t ω) ∧ IsPoissonProcess M (ν B).toNNReal P

end ProbabilityTheory
