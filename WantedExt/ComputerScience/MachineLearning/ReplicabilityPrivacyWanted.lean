/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Crypto.Privacy.Basic
public import CSLibExt.MachineLearning.PACLearning.ReplicableAlgorithms
public import MathlibExt.Probability.CorrelatedSampling

/-!
# Reductions between replicability and approximate differential privacy (wanted)

Sample-efficient conversions between replicable and approximately differentially private
algorithms for statistical tasks.

A statistical task on a measurable data space `X` with output space `Y` is a family
`𝒟 : Set (ProbabilityMeasure X)` of input laws with a set `good D ⊆ Y` of acceptable outputs for
each `D`. An `n`-sample algorithm `A : SeededSampleAlgorithm X Ω Y n` solves it with failure
probability at most `β` when `A.IsAccurate 𝒟 good β`: for each `D ∈ 𝒟` the set `good D` is
measurable, and one run of `A` on `n` independent draws from `D` lands outside it with
probability at most `β`. It is `ρ`-replicable when `A.IsReplicable Set.univ ρ`: for every
probability law `D` on `X`, two runs that share one seed, on independent `n`-samples from `D` and
with independent private randomness, give different outputs with probability at most `ρ`.
Differential privacy concerns the output law of `A` on a fixed dataset `S : Fin n → X`, that is
`A.outputKernel.sectL S ∘ₘ A.seedLaw` (draw a seed, then an output from `A.outputKernel` at that
seed and `S`). The algorithm is `(ε, δ)`-differentially private when this law, as a function of
`S`, is `DifferentiallyPrivate` for `hammingAdj` (datasets that differ in at most one entry) with
parameters `ε` and `δ`. Logarithms are natural.

* `exists_differentiallyPrivate_of_isReplicable`: replicability to approximate differential
  privacy, for failure probabilities `0 < β ≤ 1 / 2`.
* `exists_correlatedSample_isReplicable_of_differentiallyPrivate`: correlated sampling against
  the output law of a differentially private algorithm with finite output space and suitable
  parameters gives a replicable algorithm with the same output law on every dataset.
* `exists_isReplicable_and_differentiallyPrivate_of_differentiallyPrivate`: the source's claim
  that, for one constant `c`, a `(1 / 10, c / n ^ 3)`-differentially private algorithm with finite
  output space yields a `c`-replicable algorithm on `K * n ^ 2` samples and, for failure
  probabilities `0 < β ≤ 1 / 2`, `(ε, δ)`-differentially private algorithms for all `ε > 0` and
  `0 < δ ≤ 1`. The source's proofs do not establish it: they apply Corollary 3.18 to a subsampled
  algorithm whose second privacy parameter lies outside that corollary's range for large `n`.

The first and third statements take `β ≤ 1 / 2`, though the source states its results for every
`β > 0`. For `β > exp (-1 / C)` the failure bound `C * β * log (1 / β)` is below `β`. Take `nR = 0`
(so the bound on `N` forces `N = 0`), `k` outputs, `k` laws with exactly one good output each, all
different, and `A` a uniform guess from its seed: `A` is replicable with failure probability
`β = 1 - 1 / k`, and every algorithm without samples fails on some law with probability at least
`β`.

The source's computational separation between differential privacy and replicability is not
stated in this file.

## References

* M. Bun, M. Gaboardi, M. Hopkins, R. Impagliazzo, R. Lei, T. Pitassi, S. Sivakumar, J. Sorrell,
  "Stability is Stable: Connections between Replicability, Privacy, and Adaptive Generalization",
  STOC (2023), arXiv:2303.12921v2, Theorem 3.1 and Algorithm 1, Corollary 3.18, Theorems 6.1 and 6.2
  and their proofs, Sections 1.1.1, 1.1.2, 4 and 6.
-/

set_option autoImplicit false

universe u

open MeasureTheory ProbabilityTheory Cslib.Crypto.Privacy MathlibExt.Probability.CorrelatedSampling
open scoped ENNReal unitInterval

namespace Cslib.MachineLearning.PACLearning.SeededSampleAlgorithm

/-- **Replicability to approximate differential privacy.** There is a constant $C > 0$ with the
following property. Let $X$, $\Omega$ and $Y$ be measurable spaces, with measurable equality on $Y$,
and let a statistical task be given by a set $\mathcal{D}$ of probability measures on $X$ and, for
each $D$, a set $\mathrm{good}(D) \subseteq Y$ of acceptable outputs. Let $n_R \in \mathbb{N}$, let
$A$ be an $n_R$-sample algorithm with seed space $\Omega$ (a seed law on $\Omega$ and, for each seed
and each sample in $X^{n_R}$, an output law on $Y$), and let $0 < \beta \le 1/2$. Suppose that $A$
is $1/100$-replicable for every probability law on $X$: for every probability law $D$ on $X$, two
runs that share one seed, on independent samples of $n_R$ draws from $D$ and with independent
private randomness, give different outputs with probability at most $1/100$. Suppose also that $A$
solves the task with failure probability at most $\beta$: for each $D \in \mathcal{D}$ the set
$\mathrm{good}(D)$ is measurable, and a run on $n_R$ independent draws from $D$ lands outside it
with probability at most $\beta$. Then for all $0 < \varepsilon \le 1$ and $0 < \delta \le 1$ there
are $N \in \mathbb{N}$ with
$N \le n_R \cdot C\,(\log(1/\delta)\log(1/\beta)/\varepsilon + \log^2(1/\beta))$, for the natural
logarithm, and an $N$-sample algorithm $B$, with seed space in the universe of $\Omega$, that solves
the task with failure probability at most $C \beta \log(1/\beta)$ and is
$(\varepsilon, \delta)$-differentially private: its output law $P_S$ on a dataset $S \in X^N$ (draw
a seed, then an output at that seed and $S$) satisfies
$P_S(E) \le e^{\varepsilon} P_{S'}(E) + \delta$ for every measurable $E \subseteq Y$ and all
datasets $S$ and $S'$ that differ in at most one entry.

Source claims: the source states Theorem 3.1 (p. 17) for every $\beta > 0$. For $\beta$ near $1$
the failure bound $C \beta \log(1/\beta)$ fails; the statement above takes $0 < \beta \le 1/2$.

Source: M. Bun, M. Gaboardi, M. Hopkins, R. Impagliazzo, R. Lei, T. Pitassi, S. Sivakumar,
J. Sorrell, "Stability is Stable: Connections between Replicability, Privacy, and Adaptive
Generalization", STOC (2023), arXiv:2303.12921v2, Theorem 3.1 and Algorithm 1 (pp. 17–18). -/
public theorem_wanted exists_differentiallyPrivate_of_isReplicable :
    ∃ C : ℝ, 0 < C ∧
      ∀ {X : Type*} {Ω : Type u} {Y : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
        [MeasurableSpace Y] [MeasurableEq Y] (𝒟 : Set (ProbabilityMeasure X))
        (good : ProbabilityMeasure X → Set Y) (nR : ℕ) (A : SeededSampleAlgorithm X Ω Y nR)
        (β : ℝ), 0 < β → β ≤ 1 / 2 →
        A.IsReplicable Set.univ (1 / 100) → A.IsAccurate 𝒟 good (ENNReal.ofReal β) →
        ∀ ε δ : ℝ, 0 < ε → ε ≤ 1 → 0 < δ → δ ≤ 1 →
        ∃ N : ℕ,
          (N : ℝ) ≤ nR * (C * (Real.log (1 / δ) * Real.log (1 / β) / ε + Real.log (1 / β) ^ 2)) ∧
          ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (B : SeededSampleAlgorithm X Ω' Y N),
            DifferentiallyPrivate hammingAdj
              (fun S : Fin N → X ↦ B.outputKernel.sectL S ∘ₘ (B.seedLaw : Measure Ω'))
              ε (ENNReal.ofReal δ) ∧
            B.IsAccurate 𝒟 good (ENNReal.ofReal (C * (β * Real.log (1 / β))))

/-- **Correlated sampling makes a differentially private algorithm replicable.** There are constants
$\rho_0 > 0$ and $C > 0$ with the following property. Let $X$, $\Omega$ and $Y$ be measurable
spaces, with $Y$ finite, nonempty and with measurable singletons. Let $m \in \mathbb{N}$, let $A$ be
an $m$-sample algorithm with seed space $\Omega$, and write $Q_S$ for its output law on a dataset
$S \in X^m$ (draw a seed, then an output at that seed and $S$). Let $d \in Y$, let $0 < \rho < 1$
with $\rho < \rho_0$, let $\varepsilon = \rho / \sqrt{8 m \log(1/\rho)}$ for the natural logarithm,
and let $0 \le \delta \le \varepsilon \rho^6 / m^2$; for $m = 0$, division by zero makes
$\varepsilon = 0$ and $\delta = 0$. Suppose that $A$ is $(\varepsilon, \delta)$-differentially
private: $Q_S(E) \le e^{\varepsilon} Q_{S'}(E) + \delta$ for every $E \subseteq Y$ and all datasets
$S$ and $S'$ that differ in at most one entry. Run $A$ through correlated sampling against its own
output law: the seed is a sequence $(y_0, h_0), (y_1, h_1), \dots$ of independent pairs, with $y_k$
uniform on $Y$ and $h_k$ uniform on $[0, 1]$ independently, and on a seed and a dataset $S$ the
output is the label $y_k$ of the first pair with $h_k < Q_S(\{y_k\})$, or $d$ if there is none. Then
there is an $m$-sample algorithm $B$ with this seed law whose output law at each seed and dataset is
the point mass at this output. It is $C\rho$-replicable for every probability law on $X$: for every
probability law $D$ on $X$, two runs of $B$ that share one seed, on independent samples of $m$ draws
from $D$, give different outputs with probability at most $C\rho$. Its output law on each dataset
$S$ is $Q_S$.

Source: M. Bun, M. Gaboardi, M. Hopkins, R. Impagliazzo, R. Lei, T. Pitassi, S. Sivakumar,
J. Sorrell, "Stability is Stable: Connections between Replicability, Privacy, and Adaptive
Generalization", STOC (2023), arXiv:2303.12921v2, Corollary 3.18 and Section 1.1.2. -/
public theorem_wanted exists_correlatedSample_isReplicable_of_differentiallyPrivate :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∃ C : ℝ, 0 < C ∧
      ∀ {X Ω Y : Type*} [MeasurableSpace X] [MeasurableSpace Ω] [MeasurableSpace Y]
        [Fintype Y] [Nonempty Y] [MeasurableSingletonClass Y] (m : ℕ)
        (A : SeededSampleAlgorithm X Ω Y m) (d : Y) (ρ ε : ℝ) (δ : ℝ≥0∞),
        0 < ρ → ρ < 1 → ρ < ρ₀ → ε = ρ / Real.sqrt (8 * m * Real.log (1 / ρ)) →
        δ ≤ ENNReal.ofReal (ε * ρ ^ 6 / (m : ℝ) ^ 2) →
        DifferentiallyPrivate hammingAdj
          (fun S : Fin m → X ↦ A.outputKernel.sectL S ∘ₘ (A.seedLaw : Measure Ω)) ε δ →
        ∃ B : SeededSampleAlgorithm X (ℕ → Y × I) Y m,
          (B.seedLaw : Measure (ℕ → Y × I)) = continuousSeed Y ∧
          (∀ (z : ℕ → Y × I) (S : Fin m → X), B.outputKernel (z, S) =
            Measure.dirac (continuousSample d (fun y ↦ Set.projIcc 0 1 zero_le_one
              ((A.outputKernel.sectL S ∘ₘ (A.seedLaw : Measure Ω)).real {y})) z)) ∧
          B.IsReplicable Set.univ (ENNReal.ofReal (C * ρ)) ∧
          ∀ S : Fin m → X, B.outputKernel.sectL S ∘ₘ (B.seedLaw : Measure (ℕ → Y × I)) =
            A.outputKernel.sectL S ∘ₘ (A.seedLaw : Measure Ω)

/-- **Constant replicability and amplification of δ from weak differential privacy.** The source
states (Theorems 6.1 and 6.2 and their proofs, pp. 67–68) that there is a constant $c > 0$ with the
two properties below. In them, $X$, $\Omega$ and $Y$ are measurable spaces
with $Y$ finite and with measurable singletons, a statistical task is given by a set $\mathcal{D}$
of probability measures on $X$ and sets $\mathrm{good}(D) \subseteq Y$, and $A$ is an $n$-sample
algorithm with seed space $\Omega$, for some $n \in \mathbb{N}$, that is
$(1/10, c/n^3)$-differentially private: its output law $P_S$ on a dataset $S \in X^n$ (draw a seed,
then an output at that seed and $S$) satisfies $P_S(E) \le e^{1/10} P_{S'}(E) + c/n^3$ for every
$E \subseteq Y$ and all datasets $S$ and $S'$ that differ in at most one entry (for $n = 0$,
division by zero makes $c/n^3 = 0$). An algorithm solves the task with failure probability at most
$\beta$ when, for each $D \in \mathcal{D}$, the set $\mathrm{good}(D)$ is measurable and a run on
independent draws from $D$ lands outside it with probability at most $\beta$; it is
$\rho$-replicable when, for every probability law $D$ on $X$, two runs that share one seed, on
independent samples from $D$ and with independent private randomness, give different outputs with
probability at most $\rho$. The algorithms that the properties provide have seed spaces in the
universe of $\Omega$.

1. There is $K \in \mathbb{N}$ with $K > 0$ such that for all such $X$, $\Omega$, $Y$, tasks, $n$
   and $A$, and every $\beta \in [0, \infty]$: if $A$ solves the task with failure probability at
   most $\beta$, then some $K n^2$-sample algorithm is $c$-replicable and solves the task with
   failure probability at most $\beta$.
2. There is $C > 0$ such that for all such $X$, $\Omega$, $Y$, tasks, $n$ and $A$, and every
   $0 < \beta \le 1/2$: if $A$ solves the task with failure probability at most $\beta$, then for
   all $\varepsilon > 0$ and $0 < \delta \le 1$ there are $N \in \mathbb{N}$ with
   $N \le C\,(\log(1/\delta)\log(1/\beta)/\varepsilon + \log^2(1/\beta))\, n^2$, for the natural
   logarithm, and an $N$-sample algorithm that is $(\varepsilon, \delta)$-differentially private, in
   the sense above, and solves the task with failure probability at most $C \beta \log(1/\beta)$.

The source's proofs of both properties apply Corollary 3.18 (p. 25) to the algorithm that runs $A$
on $n$ of $m = K n^2$ given points, drawn without replacement, whose second privacy parameter is
$c K / m^2$ (Lemma 2.9, p. 14). For a replicability parameter $\rho$, that corollary allows a second
privacy parameter of at most $\rho^7 / (m^2 \sqrt{8 m \log(1/\rho)})$, which is below $c K / m^2$
for all large $m$, so the source does not prove these two properties.

Source: M. Bun, M. Gaboardi, M. Hopkins, R. Impagliazzo, R. Lei, T. Pitassi, S. Sivakumar,
J. Sorrell, "Stability is Stable: Connections between Replicability, Privacy, and Adaptive
Generalization", STOC (2023), arXiv:2303.12921v2, Theorems 6.1 and 6.2 and their proofs. -/
public theorem_wanted exists_isReplicable_and_differentiallyPrivate_of_differentiallyPrivate :
    ∃ c : ℝ, 0 < c ∧
      (∃ K : ℕ, 0 < K ∧
        ∀ {X : Type*} {Ω : Type u} {Y : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
          [MeasurableSpace Y] [Finite Y] [MeasurableSingletonClass Y]
          (𝒟 : Set (ProbabilityMeasure X)) (good : ProbabilityMeasure X → Set Y) (n : ℕ)
          (A : SeededSampleAlgorithm X Ω Y n) (β : ℝ≥0∞),
          DifferentiallyPrivate hammingAdj
            (fun S : Fin n → X ↦ A.outputKernel.sectL S ∘ₘ (A.seedLaw : Measure Ω))
            (1 / 10) (ENNReal.ofReal (c / (n : ℝ) ^ 3)) →
          A.IsAccurate 𝒟 good β →
          ∃ (Ω' : Type u) (_ : MeasurableSpace Ω')
            (B : SeededSampleAlgorithm X Ω' Y (K * n ^ 2)),
            B.IsReplicable Set.univ (ENNReal.ofReal c) ∧ B.IsAccurate 𝒟 good β) ∧
      ∃ C : ℝ, 0 < C ∧
        ∀ {X : Type*} {Ω : Type u} {Y : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
          [MeasurableSpace Y] [Finite Y] [MeasurableSingletonClass Y]
          (𝒟 : Set (ProbabilityMeasure X)) (good : ProbabilityMeasure X → Set Y) (n : ℕ)
          (A : SeededSampleAlgorithm X Ω Y n) (β : ℝ), 0 < β → β ≤ 1 / 2 →
          DifferentiallyPrivate hammingAdj
            (fun S : Fin n → X ↦ A.outputKernel.sectL S ∘ₘ (A.seedLaw : Measure Ω))
            (1 / 10) (ENNReal.ofReal (c / (n : ℝ) ^ 3)) →
          A.IsAccurate 𝒟 good (ENNReal.ofReal β) →
          ∀ ε δ : ℝ, 0 < ε → 0 < δ → δ ≤ 1 →
          ∃ N : ℕ, (N : ℝ) ≤ C * (Real.log (1 / δ) * Real.log (1 / β) / ε +
              Real.log (1 / β) ^ 2) * (n : ℝ) ^ 2 ∧
            ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (B : SeededSampleAlgorithm X Ω' Y N),
              DifferentiallyPrivate hammingAdj
                (fun S : Fin N → X ↦ B.outputKernel.sectL S ∘ₘ (B.seedLaw : Measure Ω'))
                ε (ENNReal.ofReal δ) ∧
              B.IsAccurate 𝒟 good (ENNReal.ofReal (C * (β * Real.log (1 / β))))

end Cslib.MachineLearning.PACLearning.SeededSampleAlgorithm
