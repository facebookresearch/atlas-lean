/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.PairClosureSIR
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Hasse

/-!
# Exact pair closures for SIR epidemics on triplets and trees

Pellis, House and Keeling study the non-Markovian SIR epidemic of
`Domains.Biology.Epidemiology.PairClosureSIR` and whether the pair closures reconstruct the exact
probabilities of three nodes from their pair and single-node marginals. The statements below are:

* `openClosure_ISS_ISI_of_isAcyclic`: on a tree-like network, the unclustered closure of a
  connected triplet `(i, j, k)` is exact for the states `ISS` and `ISI`, for every infectious
  period law and every initial state (Theorem 1, Section 8.1; its case of the open triplet started
  from `ISS` or `ISI` is Proposition 1, Section 4);
* `openClosure_eq_pTriple_of_dirac`: for a constant infectious period, the unclustered closure of
  the open triplet is exact for every state and every initial state (Proposition 2);
* `kirkwoodClosure_oneStepClosure_eq_pTriple_of_dirac`, `isMaxEntropy_pTriple_of_dirac`: for a
  constant infectious period, the Kirkwood, one-step iterative-scaling and maximum-entropy
  closures of the closed triangle are exact (Proposition 3);
* `exists_openClosure_ne_pTriple_of_exp`, `exists_closure_ne_pTriple_of_exp`: for exponential
  infectious periods the closures are not exact in general.

The infectious periods may have any law on `[0, ∞]`, so infinite periods, which the source does
not consider, are allowed. For a contact rate `τ ≤ 0` the law of the epidemic is the zero measure
and all the probabilities vanish, so the equalities below do not assume `0 < τ`. The source proves
Theorem 1 for any model of infection spread in which susceptibles escape infection independently
from each of their infected neighbours and never return to the susceptible state (and, with `I`
replaced by `E`, for Reed–Frost-type models); only its application to the SIR model is stated
here, since that class of models is not defined by the source beyond the SIR, SEIR and
Reed–Frost-type models it lists.

## References

* L. Pellis, T. House and M. J. Keeling, *Exact and approximate moment closures for
  non-Markovian network epidemics*, Journal of Theoretical Biology 382 (2015) 160–177,
  doi:10.1016/j.jtbi.2015.04.039 (arXiv:1505.03354v1): Sections 4, 5 and 8; proposition and
  theorem numbers follow the arXiv version.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.PairClosureSIRWanted

open Domains.Biology.Epidemiology.PairClosureSIR MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-- **The unclustered closure is exact for `ISS` and `ISI` on a tree-like network** (Pellis, House
and Keeling, Theorem 1; its case of the open triplet started from `ISS` or `ISI` is
Proposition 1). On a finite acyclic graph `G`, for a connected triplet `(i, j, k)`
(`i ~ j ~ k`, `i ≠ k`), any probability law `μ` of the infectious period on `[0, ∞]` (the source's
periods are finite), any initial state `x₀` and any time `t`, the unclustered closure
`p_{ij}(AB) p_{jk}(BC) / p_j(B)` equals `p(ABC)` for `(A, B, C) = (I, S, S)` and `(I, S, I)`. For
a contact rate `τ ≤ 0` all the probabilities are `0`.

Source: L. Pellis, T. House and M. J. Keeling, "Exact and approximate moment closures for
non-Markovian network epidemics", arXiv:1505.03354v1, Section 8.1, Theorem 1, and Section 4,
Proposition 1; published in Journal of Theoretical Biology 382 (2015) 160–177
(doi:10.1016/j.jtbi.2015.04.039). -/
theorem_wanted openClosure_ISS_ISI_of_isAcyclic {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.IsAcyclic) {i j k : V} (hij : G.Adj i j)
    (hjk : G.Adj j k) (hik : i ≠ k) (μ : Measure ℝ≥0∞) [IsProbabilityMeasure μ] (τ : ℝ)
    (x₀ : V → State) (t : ℝ≥0) :
    openClosure (pPair G μ τ x₀ t i j) (pPair G μ τ x₀ t j k) (pSingle G μ τ x₀ t j)
        State.I State.S State.S = pTriple G μ τ x₀ t i j k State.I State.S State.S ∧
      openClosure (pPair G μ τ x₀ t i j) (pPair G μ τ x₀ t j k) (pSingle G μ τ x₀ t j)
        State.I State.S State.I = pTriple G μ τ x₀ t i j k State.I State.S State.I

/-- **Constant infectious period, open triplet** (Pellis, House and Keeling, Proposition 2). For the
SIR model on the open triplet `0 — 1 — 2` with a constant infectious period `c`, the unclustered
closure equals the exact probability, `p_o(ABC) = p(ABC)`, for all states `A, B, C`, all times and
all initial states.

Source: L. Pellis, T. House and M. J. Keeling, "Exact and approximate moment closures for
non-Markovian network epidemics", arXiv:1505.03354v1, Section 5, Proposition 2;
published in Journal of Theoretical Biology 382 (2015) 160–177
(doi:10.1016/j.jtbi.2015.04.039). -/
theorem_wanted openClosure_eq_pTriple_of_dirac (τ : ℝ) (c : ℝ≥0)
    (x₀ : Fin 3 → State) (t : ℝ≥0) (a b d : State) :
    openClosure (pPair (SimpleGraph.pathGraph 3) (Measure.dirac (c : ℝ≥0∞)) τ x₀ t 0 1)
        (pPair (SimpleGraph.pathGraph 3) (Measure.dirac (c : ℝ≥0∞)) τ x₀ t 1 2)
        (pSingle (SimpleGraph.pathGraph 3) (Measure.dirac (c : ℝ≥0∞)) τ x₀ t 1) a b d =
      pTriple (SimpleGraph.pathGraph 3) (Measure.dirac (c : ℝ≥0∞)) τ x₀ t 0 1 2 a b d

/-- **Constant infectious period, closed triangle** (Pellis, House and Keeling, Proposition 3). For
the SIR model on the triangle with a constant infectious period `c`, the Kirkwood closure and the
one-step iterative-scaling closure equal the exact probability, for all states, times and initial
states.

Source: L. Pellis, T. House and M. J. Keeling, "Exact and approximate moment closures for
non-Markovian network epidemics", arXiv:1505.03354v1, Section 5, Proposition 3;
published in Journal of Theoretical Biology 382 (2015) 160–177
(doi:10.1016/j.jtbi.2015.04.039). -/
theorem_wanted kirkwoodClosure_oneStepClosure_eq_pTriple_of_dirac (τ : ℝ)
    (c : ℝ≥0) (x₀ : Fin 3 → State) (t : ℝ≥0) (a b d : State) :
    kirkwoodClosure (pPair ⊤ (Measure.dirac (c : ℝ≥0∞)) τ x₀ t 0 1)
        (pPair ⊤ (Measure.dirac (c : ℝ≥0∞)) τ x₀ t 1 2)
        (pPair ⊤ (Measure.dirac (c : ℝ≥0∞)) τ x₀ t 0 2)
        (pSingle ⊤ (Measure.dirac (c : ℝ≥0∞)) τ x₀ t 0)
        (pSingle ⊤ (Measure.dirac (c : ℝ≥0∞)) τ x₀ t 1)
        (pSingle ⊤ (Measure.dirac (c : ℝ≥0∞)) τ x₀ t 2) a b d =
        pTriple ⊤ (Measure.dirac (c : ℝ≥0∞)) τ x₀ t 0 1 2 a b d ∧
      oneStepClosure (pPair ⊤ (Measure.dirac (c : ℝ≥0∞)) τ x₀ t 0 1)
        (pPair ⊤ (Measure.dirac (c : ℝ≥0∞)) τ x₀ t 1 2)
        (pPair ⊤ (Measure.dirac (c : ℝ≥0∞)) τ x₀ t 0 2)
        (pSingle ⊤ (Measure.dirac (c : ℝ≥0∞)) τ x₀ t 1) a b d =
        pTriple ⊤ (Measure.dirac (c : ℝ≥0∞)) τ x₀ t 0 1 2 a b d

/-- **Constant infectious period, closed triangle, maximum entropy** (Pellis, House and Keeling,
Proposition 3). For the SIR model on the triangle with a constant infectious period and `τ > 0`,
the exact distribution `p(ABC)` is the maximum-entropy distribution with its own single-node and
pair marginals (so that the maximum-entropy closure is exact).

Source: L. Pellis, T. House and M. J. Keeling, "Exact and approximate moment closures for
non-Markovian network epidemics", arXiv:1505.03354v1, Section 5, Proposition 3;
published in Journal of Theoretical Biology 382 (2015) 160–177
(doi:10.1016/j.jtbi.2015.04.039). -/
theorem_wanted isMaxEntropy_pTriple_of_dirac {τ : ℝ} (hτ : 0 < τ) (c : ℝ≥0)
    (x₀ : Fin 3 → State) (t : ℝ≥0) :
    IsMaxEntropy (pPair ⊤ (Measure.dirac (c : ℝ≥0∞)) τ x₀ t 0 1)
      (pPair ⊤ (Measure.dirac (c : ℝ≥0∞)) τ x₀ t 1 2)
      (pPair ⊤ (Measure.dirac (c : ℝ≥0∞)) τ x₀ t 0 2)
      (pSingle ⊤ (Measure.dirac (c : ℝ≥0∞)) τ x₀ t 0)
      (pSingle ⊤ (Measure.dirac (c : ℝ≥0∞)) τ x₀ t 1)
      (pSingle ⊤ (Measure.dirac (c : ℝ≥0∞)) τ x₀ t 2)
      (pTriple ⊤ (Measure.dirac (c : ℝ≥0∞)) τ x₀ t 0 1 2)

/-- **Exponential infectious periods: the unclustered closure is not exact in general** (Pellis,
House and Keeling, Section 4). For infectious periods of exponential law, the unclustered closure
of the open triplet `0 — 1 — 2` differs from the exact probability for some contact rate,
recovery rate, initial state, time and states (the source's example is `τ = γ = 1`, `t = 1`,
`x₀ = (S, I, S)` and `(S, R, S)`).

Source: L. Pellis, T. House and M. J. Keeling, "Exact and approximate moment closures for
non-Markovian network epidemics", arXiv:1505.03354v1, Section 4;
published in Journal of Theoretical Biology 382 (2015) 160–177
(doi:10.1016/j.jtbi.2015.04.039). -/
theorem_wanted exists_openClosure_ne_pTriple_of_exp :
    ∃ (τ γ : ℝ) (_ : 0 < τ) (_ : 0 < γ) (x₀ : Fin 3 → State) (t : ℝ≥0) (a b d : State),
      openClosure (pPair (SimpleGraph.pathGraph 3) ((expMeasure γ).map ENNReal.ofReal) τ x₀ t 0 1)
          (pPair (SimpleGraph.pathGraph 3) ((expMeasure γ).map ENNReal.ofReal) τ x₀ t 1 2)
          (pSingle (SimpleGraph.pathGraph 3) ((expMeasure γ).map ENNReal.ofReal) τ x₀ t 1) a b d ≠
        pTriple (SimpleGraph.pathGraph 3) ((expMeasure γ).map ENNReal.ofReal) τ x₀ t 0 1 2 a b d

/-- **Exponential infectious periods: no closure of the triangle is exact in general** (Pellis,
House and Keeling, Section 4). For infectious periods of exponential law, each of the Kirkwood,
one-step iterative-scaling and maximum-entropy closures of the closed triangle differs from the
exact probability for some contact rate, recovery rate, initial state, time and states.

Source: L. Pellis, T. House and M. J. Keeling, "Exact and approximate moment closures for
non-Markovian network epidemics", arXiv:1505.03354v1, Section 4;
published in Journal of Theoretical Biology 382 (2015) 160–177
(doi:10.1016/j.jtbi.2015.04.039). -/
theorem_wanted exists_closure_ne_pTriple_of_exp :
    (∃ (τ γ : ℝ) (_ : 0 < τ) (_ : 0 < γ) (x₀ : Fin 3 → State) (t : ℝ≥0) (a b d : State),
      kirkwoodClosure (pPair ⊤ ((expMeasure γ).map ENNReal.ofReal) τ x₀ t 0 1)
          (pPair ⊤ ((expMeasure γ).map ENNReal.ofReal) τ x₀ t 1 2)
          (pPair ⊤ ((expMeasure γ).map ENNReal.ofReal) τ x₀ t 0 2)
          (pSingle ⊤ ((expMeasure γ).map ENNReal.ofReal) τ x₀ t 0)
          (pSingle ⊤ ((expMeasure γ).map ENNReal.ofReal) τ x₀ t 1)
          (pSingle ⊤ ((expMeasure γ).map ENNReal.ofReal) τ x₀ t 2) a b d ≠
        pTriple ⊤ ((expMeasure γ).map ENNReal.ofReal) τ x₀ t 0 1 2 a b d) ∧
    (∃ (τ γ : ℝ) (_ : 0 < τ) (_ : 0 < γ) (x₀ : Fin 3 → State) (t : ℝ≥0) (a b d : State),
      oneStepClosure (pPair ⊤ ((expMeasure γ).map ENNReal.ofReal) τ x₀ t 0 1)
          (pPair ⊤ ((expMeasure γ).map ENNReal.ofReal) τ x₀ t 1 2)
          (pPair ⊤ ((expMeasure γ).map ENNReal.ofReal) τ x₀ t 0 2)
          (pSingle ⊤ ((expMeasure γ).map ENNReal.ofReal) τ x₀ t 1) a b d ≠
        pTriple ⊤ ((expMeasure γ).map ENNReal.ofReal) τ x₀ t 0 1 2 a b d) ∧
    (∃ (τ γ : ℝ) (_ : 0 < τ) (_ : 0 < γ) (x₀ : Fin 3 → State) (t : ℝ≥0),
      ¬ IsMaxEntropy (pPair ⊤ ((expMeasure γ).map ENNReal.ofReal) τ x₀ t 0 1)
          (pPair ⊤ ((expMeasure γ).map ENNReal.ofReal) τ x₀ t 1 2)
          (pPair ⊤ ((expMeasure γ).map ENNReal.ofReal) τ x₀ t 0 2)
          (pSingle ⊤ ((expMeasure γ).map ENNReal.ofReal) τ x₀ t 0)
          (pSingle ⊤ ((expMeasure γ).map ENNReal.ofReal) τ x₀ t 1)
          (pSingle ⊤ ((expMeasure γ).map ENNReal.ofReal) τ x₀ t 2)
          (pTriple ⊤ ((expMeasure γ).map ENNReal.ofReal) τ x₀ t 0 1 2))

end WantedExt.Biology.Epidemiology.PairClosureSIRWanted
