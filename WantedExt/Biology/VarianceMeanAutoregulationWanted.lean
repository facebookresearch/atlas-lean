/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Logic.Relation
public import Mathlib.Topology.Algebra.InfiniteSum.Real

@[expose] public section

namespace WantedExt.Biology.VarianceMeanAutoregulationWanted

open scoped BigOperators

/-- The relative growth rate $h_n = f_n / g_n$ of a single gene, read as $0$ when $g_n = 0$:
$f_n$ is the birth rate from $n - 1$ to $n$ and $g_n$ the per-molecule degradation rate, so
the death rate from $n$ to $n - 1$ is $n g_n$. Only the values at $n \ge 1$ carry the
biological meaning. -/
noncomputable def relGrowth (f g : ℕ → ℝ) : ℕ → ℝ := fun n => f n / g n

/-- The mean $\sum_n n P_n$ of a real sequence $P_n$ on the counts $n = 0, 1, 2, \dots$, such
as the stationary distribution of the mRNA (or protein) count; the series is taken to be $0$
when it does not converge absolutely. -/
noncomputable def statMean (P : ℕ → ℝ) : ℝ := ∑' (n : ℕ), (n : ℝ) * P n

/-- The variance $\sum_n (n - \mu)^2 P_n$ of a real sequence $P_n$ on the counts, where
$\mu = \sum_n n P_n$ is its mean; the series is taken to be $0$ when it does not converge
absolutely. -/
noncomputable def statVariance (P : ℕ → ℝ) : ℝ :=
  ∑' (n : ℕ), (((n : ℝ) - statMean P) ^ 2 * P n)

/-- The variance-to-mean ratio $\mathrm{VMR} = \mathrm{Var} / \mathbb E$ of a real sequence
$P_n$ on the counts, its variance divided by its mean, read as $0$ when the mean is $0$. -/
noncomputable def vmr (P : ℕ → ℝ) : ℝ := statVariance P / statMean P

/-- **Variance-to-mean ratio and autoregulation of a single gene.**
Let `X` be the mRNA (or protein) count of an autonomously expressed gene,
modelled as a birth-death chain with birth rates `f n ≥ 0` (from `n - 1` to `n`)
and per-molecule degradation rates `g n > 0`, with `f 1 > 0`, and let
`P` be a stationary distribution with finite mean and variance, so
`P n = P (n - 1) * h n / n` with `h = relGrowth f g`.
The gene has positive (negative) autoregulation if `h (n+1) > h n`
(`h (n+1) < h n`) for some `n ≥ 1`.

*Lemma.* If `h` is nondecreasing on positive levels then `VMR ≥ 1`; if `h` is
nonincreasing then `VMR ≤ 1`; in either case equality holds iff `h` is constant.
*Proposition.* Hence `VMR > 1` implies positive autoregulation at some level,
`VMR < 1` implies negative autoregulation at some level, and `VMR = 1` means
either no autoregulation or both signs at different levels. Only positivity of
`g` is used; no shape assumption on the degradation rates is needed.
For constant `h` the stationary law is Poisson (background fact, not stated).

Finite mean and variance are rendered as summability of `n * P n` and
`n^2 * P n`; monotonicity, constancy and autoregulation are indexed by
`∀/∃ n, ... (n+1) ... (n+2)` so only positive levels are constrained.

Source: Y. Wang and S. He, "Inference on autoregulation in gene expression with
variance-to-mean ratio", Journal of Mathematical Biology (2023), single-gene
setup (Eq. (1)), Example 1, Lemma 1, Proposition 1 and the proof of Lemma 1,
https://doi.org/10.1007/s00285-023-01924-6, PMCID PMC10154285. -/
public theorem_wanted vmr_autoregulation (f g P : ℕ → ℝ)
    (hg : ∀ n, 0 < g (n + 1))
    (hf : ∀ n, 0 ≤ f (n + 1))
    (hf1 : 0 < f 1)
    (hP_nonneg : ∀ n, 0 ≤ P n)
    (hP_sum : ∑' n, P n = 1)
    (hP_bal : ∀ n, P (n + 1) = P n * relGrowth f g (n + 1) / ((n + 1 : ℕ) : ℝ))
    (hMean : Summable (fun n : ℕ => (n : ℝ) * P n))
    (hSecond : Summable (fun n : ℕ => (n : ℝ) ^ 2 * P n)) :
    ((∀ n, relGrowth f g (n + 1) ≤ relGrowth f g (n + 2)) → 1 ≤ vmr P) ∧
    ((∀ n, relGrowth f g (n + 2) ≤ relGrowth f g (n + 1)) → vmr P ≤ 1) ∧
    ((∀ n, relGrowth f g (n + 1) ≤ relGrowth f g (n + 2)) →
      (vmr P = 1 ↔ ∃ c, ∀ n, relGrowth f g (n + 1) = c)) ∧
    ((∀ n, relGrowth f g (n + 2) ≤ relGrowth f g (n + 1)) →
      (vmr P = 1 ↔ ∃ c, ∀ n, relGrowth f g (n + 1) = c)) ∧
    (1 < vmr P → ∃ n, relGrowth f g (n + 1) < relGrowth f g (n + 2)) ∧
    (vmr P < 1 → ∃ n, relGrowth f g (n + 2) < relGrowth f g (n + 1)) ∧
    (vmr P = 1 → (∃ c, ∀ n, relGrowth f g (n + 1) = c) ∨
      ((∃ n, relGrowth f g (n + 1) < relGrowth f g (n + 2)) ∧
        (∃ n, relGrowth f g (n + 2) < relGrowth f g (n + 1))))

/-- The **stationary master equation** of the one-step Markov chain model of `m` genes: a
probability distribution `π` on the expression levels `n ∈ ℕ^m` with
`π(n) Σᵢ (fᵢ(n + eᵢ) + gᵢ(n) nᵢ) = Σᵢ (π(n + eᵢ) gᵢ(n + eᵢ)(nᵢ + 1) + π(n - eᵢ) fᵢ(n))` at every
`n`, where `eᵢ` is the `i`-th unit vector and the second term is counted only when `nᵢ ≥ 1`.
Here `fᵢ(n)` is the rate of the transition
`nᵢ - 1 → nᵢ` of coordinate `i` into the state `n`, and `gᵢ(n)` is its per-molecule degradation
rate at `n`, so `nᵢ → nᵢ - 1` has rate `gᵢ(n) nᵢ`; no transition changes more than one coordinate
by one.

Source: Y. Wang and S. He, "Inference on autoregulation in gene expression with
variance-to-mean ratio", Journal of Mathematical Biology (2023), multi-gene setup, Eq. (3) with
its left side set to `0`, https://doi.org/10.1007/s00285-023-01924-6, PMCID PMC10154285. -/
def IsOneStepStationary {m : ℕ} (f g : Fin m → (Fin m → ℕ) → ℝ) (π : (Fin m → ℕ) → ℝ) :
    Prop :=
  (∀ n, 0 ≤ π n) ∧ HasSum π 1 ∧
    ∀ n : Fin m → ℕ,
      π n * ∑ i, (f i (Function.update n i (n i + 1)) + g i n * n i) =
        ∑ i, (π (Function.update n i (n i + 1)) * g i (Function.update n i (n i + 1)) *
            ((n i : ℝ) + 1) +
          if 0 < n i then π (Function.update n i (n i - 1)) * f i n else 0)

/-- In the one-step Markov chain model with production rates `fᵢ` and per-molecule
degradation rates `gᵢ`, coordinate `j` **regulates** coordinate `i` when changing only `nⱼ`
can change `fᵢ` or `gᵢ`. For `j ≠ i` these are the edges `j → i` of the regulatory network; for
`j = i` it says that `fᵢ` or `gᵢ` depends on `nᵢ`.

Source: Y. Wang and S. He, "Inference on autoregulation in gene expression with
variance-to-mean ratio", Journal of Mathematical Biology (2023), multi-gene setup and the
paragraph before Proposition 2 (ancestors, descendants and directed cycles),
https://doi.org/10.1007/s00285-023-01924-6, PMCID PMC10154285. -/
def Regulates {m : ℕ} (f g : Fin m → (Fin m → ℕ) → ℝ) (j i : Fin m) : Prop :=
  ∃ n n' : Fin m → ℕ, (∀ l, l ≠ j → n l = n' l) ∧ (f i n ≠ f i n' ∨ g i n ≠ g i n')

/-- The **marginal law** `a ↦ Σ_{n : nₖ = a} π(n)` of coordinate `k` under a distribution `π` on
the expression levels `n ∈ ℕ^m`; the series is taken to be `0` when it does not converge
absolutely.

Source: Y. Wang and S. He, "Inference on autoregulation in gene expression with
variance-to-mean ratio", Journal of Mathematical Biology (2023), Proposition 2, which bounds
the variance-to-mean ratio of this law for a stationary distribution `π`,
https://doi.org/10.1007/s00285-023-01924-6, PMCID PMC10154285. -/
noncomputable def marginalLaw {m : ℕ} (π : (Fin m → ℕ) → ℝ) (k : Fin m) (a : ℕ) : ℝ :=
  ∑' n : Fin m → ℕ, if n k = a then π n else 0

/-- **Sub-Poissonian noise requires autoregulation in acyclic networks.** Consider the
one-step Markov chain model of `m` genes with production rates `fᵢ ≥ 0` and per-molecule
degradation rates `gᵢ ≥ 0`, and a stationary distribution `π` of it (`IsOneStepStationary`).
Write `qᵢ(n) = fᵢ(n + eᵢ) + gᵢ(n) nᵢ`, with `eᵢ` the `i`-th unit vector, for the rate at which
coordinate `i` changes at `n`. Fix a coordinate `k` such that

* `k` lies on no directed cycle of the network whose edges are `j → i` for `j ≠ i` with `j`
  regulating `i` (`Regulates`),
* `fₖ(n)` does not depend on `nₖ` (no autoregulation), and
* `gₖ` is a constant `G > 0`,

and assume `Σₙ π(n) Σᵢ qᵢ(n) < ∞` and, for `i = k` and for every coordinate `i` with a directed
path to `k` in that network, `Σₙ π(n) qᵢ(n) (nₖ + 1)² < ∞`. Then the marginal law of coordinate
`k` under `π` (`marginalLaw`) has variance at least its mean, so its variance-to-mean ratio
(`vmr`) is at least `1` whenever its mean is positive.

Source: Y. Wang and S. He, "Inference on autoregulation in gene expression with
variance-to-mean ratio", Journal of Mathematical Biology (2023), multi-gene setup (Eq. (3)),
Proposition 2 and its proof, https://doi.org/10.1007/s00285-023-01924-6, PMCID PMC10154285.
The source does not prove it in this form: it states Proposition 2 with network hypotheses on
the genes (`Vₖ` lies on no directed cycle of the gene regulatory network and does not regulate
its interior factors, which are coordinates here), and its proof assumes a unique stationary
distribution of the chain of `Vₖ` and its ancestors, the limit law of that chain. The hypothesis
`G > 0` and the summability conditions are added here: the source assumes only that `gₖ` is
constant and states no summability condition. -/
public theorem_wanted subPoissonian_requires_autoregulation {m : ℕ}
    (f g : Fin m → (Fin m → ℕ) → ℝ) (_hf : ∀ i n, 0 ≤ f i n) (_hg : ∀ i n, 0 ≤ g i n)
    (π : (Fin m → ℕ) → ℝ) (_hπ : IsOneStepStationary f g π) (k : Fin m)
    (_hcycle : ¬ Relation.TransGen (fun j i => j ≠ i ∧ Regulates f g j i) k k)
    (_hauto : ∀ n n' : Fin m → ℕ, (∀ l, l ≠ k → n l = n' l) → f k n = f k n')
    (G : ℝ) (_hG : 0 < G) (_hgk : ∀ n, g k n = G)
    (_hrate : Summable fun n : Fin m → ℕ =>
      π n * ∑ i, (f i (Function.update n i (n i + 1)) + g i n * n i))
    (_hmom : ∀ i, (i = k ∨ Relation.TransGen (fun j i => j ≠ i ∧ Regulates f g j i) i k) →
      Summable fun n : Fin m → ℕ =>
        π n * (f i (Function.update n i (n i + 1)) + g i n * n i) * ((n k : ℝ) + 1) ^ 2) :
    statMean (marginalLaw π k) ≤ statVariance (marginalLaw π k) ∧
      (0 < statMean (marginalLaw π k) → 1 ≤ vmr (marginalLaw π k))

end WantedExt.Biology.VarianceMeanAutoregulationWanted
