/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.StatisticalGenetics.PedigreePeeling
public import MathlibExt.Probability.OrnsteinUhlenbeck
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Set.Card
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic

/-!
# Pedigree peeling and genome-wide linkage thresholds

Formal target statements for two theorems of statistical genetics:

1. **Elston–Stewart exact pedigree likelihood peeling (1971), with the Cannings–Thompson–Skolnick
   generalization (1978):** the likelihood
   $L = \sum_{g} \prod_{i \in F} P(g_i) \prod_{i \notin F} P(g_i \mid g_{f(i)}, g_{m(i)})
   \prod_i P(y_i \mid g_i)$ of a pedigree of $n$ individuals with $G$ genotypes each, a sum of
   $G^n$ terms, is computed exactly with $O(n G^3)$ additions and multiplications when the pedigree
   has no loops, and with $O(n G^{k+1})$ when the individuals are peeled in an order whose cutsets
   have at most $k$ members.
2. **Lander–Kruglyak genome-wide linkage threshold (1995):** for a linkage score that is a
   stationary Ornstein–Uhlenbeck process with correlation $e^{-2\rho\Delta}$ on each of $C$
   independent chromosomes of total genetic length $G$, the probability that the score reaches
   $T$ somewhere in the genome is asymptotic to $(C + 2\rho G T^2)\,\bar\Phi(T)$ as $T \to \infty$.

The pedigree likelihood, the straight-line programs that measure arithmetic cost, the marriage
and moral graphs and the peeling cutsets are defined in
`Domains.Biology.StatisticalGenetics.PedigreePeeling`. A program computes the likelihood when its
output equals the likelihood for every real assignment of the parameters, so the program depends
only on the pedigree, the genotype set and the peeling order, never on the parameter values.

The Ornstein–Uhlenbeck model of the score is a hypothesis of the second statement; the
multipoint score process that it models is not formalized here.

## References

* R. C. Elston and J. Stewart, *A general model for the genetic analysis of pedigree data*,
  Human Heredity 21 (1971), 523–542 (not read; unverified).
* C. Cannings, E. A. Thompson and M. H. Skolnick, *Probability functions on complex pedigrees*,
  Advances in Applied Probability 10 (1978), 26–61 (not read; unverified).
* E. S. Lander and L. Kruglyak, *Genetic dissection of complex traits: guidelines for
  interpreting and reporting linkage results*, Nature Genetics 11 (1995), 241–247 (not read;
  unverified).
* E. S. Lander and D. Botstein, *Mapping Mendelian factors underlying quantitative traits using
  RFLP linkage maps*, Genetics 121 (1989), 185–199 (not read; unverified).
-/

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open MathlibExt.Biology.StatisticalGenetics.Kinship
open Domains.Biology.StatisticalGenetics.PedigreePeeling
open scoped NNReal

namespace WantedExt.Biology.PedigreePeelingLinkageThresholdsWanted

/-! ## Elston–Stewart exact pedigree likelihood peeling -/

/-- **Elston–Stewart exact pedigree likelihood peeling, as a statement to prove.** There is a
natural number $C$ with the following property. Take any number $n \ge 0$ of individuals
$0, \dots, n-1$, any pedigree on them (each individual is a founder or has a father and a mother
that both precede it in the numbering, and the father may coincide with the mother), and any
finite nonempty set $\Gamma$ of genotypes, with $G = \lvert\Gamma\rvert$ elements. The likelihood
$L(x) = \sum_{g} \prod_{i=0}^{n-1} F_i(g)$ is the sum, over all maps $g$ from the individuals to
$\Gamma$, of the product of the factors $F_i(g) = \pi_i(g_i)\,\varphi_i(g_i)$ for a founder $i$
and $F_i(g) = \tau(g_f, g_m, g_i)\,\varphi_i(g_i)$ for an individual $i$ with father $f$ and
mother $m$, where $x$ assigns the real values $\pi_i(c)$ (founder priors), $\tau(a, b, c)$
(transmission probabilities) and $\varphi_i(c)$ (penetrances) to the parameters, with no
constraint on those values. A straight-line program over the parameters is a finite list of
instructions, each reading one parameter, writing a real constant, or adding or multiplying the
results of the instructions at two positions (a position that is not earlier reads as $0$); its
output is the result of its last instruction ($0$ for the empty program). A program computes
the likelihood when its output equals $L(x)$ for every assignment $x$. The marriage graph has as
vertices the individuals and the ordered pairs $(f, m)$ of individuals; an individual $i$ and a
pair $(f, m)$ are adjacent exactly when some individual has father $f$ and mother $m$, and $i$ is
$f$, is $m$, or has father $f$ and mother $m$; no two individuals and no two pairs are adjacent.
The moral graph joins two distinct individuals when both lie in $\{c, f, m\}$ for some
individual $c$ with father $f$ and mother $m$. A peeling order is a permutation $r$ of
$\{0, \dots, n-1\}$, individual $v$ being peeled at step $r(v)$; under it, the peeling cutset of
$v$ is the set of individuals $u$ with $r(v) < r(u)$ for which some walk from $v$ to $u$ in the
moral graph has each of its vertices equal to $v$, equal to $u$, or equal to an individual $y$
with $r(y) < r(v)$. Then:

1. If the marriage graph of the pedigree has no cycle, some straight-line program with at most
   $C(n+1)G^3$ instructions computes the likelihood.
2. For every peeling order $r$ and every natural number $k$ such that the peeling cutset of
   every individual under $r$ has at most $k$ members, some straight-line program with at most
   $C(n+1)G^{k+1}$ instructions computes the likelihood.

Source: R. C. Elston and J. Stewart, *A general model for the genetic analysis of pedigree
data*, Human Heredity 21 (1971), 523–542 (not read; unverified), for the peeling of pedigrees
without loops in item 1; C. Cannings, E. A. Thompson and M. H. Skolnick, *Probability functions
on complex pedigrees*, Advances in Applied Probability 10 (1978), 26–61 (not read; unverified),
for peeling a general pedigree along the cutsets of an order in item 2. The straight-line
program cost model and the explicit form of both bounds are this formalization's statement of
the operation counts; no locator in either source was checked for them. -/
theorem_wanted elston_stewart_peeling :
    ∃ C : ℕ, ∀ (n : ℕ) (P : Pedigree n) (γ : Type) [Fintype γ] [Nonempty γ],
      ((marriageGraph P).IsAcyclic →
        ∃ prog : List (SLPInstr (PedigreeParam n γ)),
          prog.length ≤ C * (n + 1) * Fintype.card γ ^ 3 ∧
          ∀ x, slpOutput prog x = pedigreeLikelihood P x) ∧
      ∀ (rank : Fin n ≃ Fin n) (k : ℕ), (∀ v, (peelingCutset P rank v).ncard ≤ k) →
        ∃ prog : List (SLPInstr (PedigreeParam n γ)),
          prog.length ≤ C * (n + 1) * Fintype.card γ ^ (k + 1) ∧
          ∀ x, slpOutput prog x = pedigreeLikelihood P x

/-! ## Lander–Kruglyak genome-wide linkage significance threshold -/

/-- **Lander–Kruglyak genome-wide linkage threshold, as a statement to prove.** Let $C \ge 1$
chromosomes $c$ have genetic lengths $L_c > 0$ (in Morgans), with total length
$G = \sum_c L_c$, and let $\rho$ be a real number. Suppose that, under a probability measure
$\mathbb P$, the linkage score $Z_c(t)$ at map position $t \ge 0$ of chromosome $c$ is, for each
$c$, a stationary Ornstein–Uhlenbeck process with rate $2\rho$ and noise amplitude $2\sqrt\rho$:
the rate $2\rho$ is positive, and $Z_c$ is a centered Gaussian process with
$\operatorname{Cov}(Z_c(s), Z_c(t)) = \frac{(2\sqrt\rho)^2}{4\rho}\, e^{-2\rho\lvert t-s\rvert}
= e^{-2\rho\lvert t-s\rvert}$ for all positions $s, t \ge 0$. Suppose also that every path
$t \mapsto Z_c(t)$ is continuous, and that the processes $Z_c$ of the different chromosomes are
mutually independent as random functions of $t \ge 0$ (with the product $\sigma$-algebra on
functions). Write $\bar\Phi(T)$ for the standard normal probability of the interval
$(T, \infty)$. Then, as $T \to \infty$, the ratio of the probability that $Z_c(t) \ge T$ for
some chromosome $c$ and some position $0 \le t \le L_c$ to $(C + 2\rho G T^2)\,\bar\Phi(T)$
tends to $1$.

Source: E. S. Lander and L. Kruglyak, *Genetic dissection of complex traits: guidelines for
interpreting and reporting linkage results*, Nature Genetics 11 (1995), 241–247 (not read;
unverified), for the approximation $(C + 2\rho G T^2)\,\bar\Phi(T)$ of the genome-wide
probability; E. S. Lander and D. Botstein, *Mapping Mendelian factors underlying quantitative
traits using RFLP linkage maps*, Genetics 121 (1989), 185–199 (not read; unverified), for the
Ornstein–Uhlenbeck model of the score. The form of the statement as a limit of the ratio as
$T \to \infty$, under exactly the hypotheses above, is this formalization's reading of the cited
approximation; no locator in either source was checked for it. -/
theorem_wanted lander_kruglyak_genome_wide_threshold
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {C : ℕ} (hC : 0 < C) (L : Fin C → ℝ) (hL : ∀ c, 0 < L c) (ρ : ℝ)
    (Z : Fin C → ℝ≥0 → Ω → ℝ)
    (hOU : ∀ c, IsStationaryOrnsteinUhlenbeck (2 * ρ) (2 * Real.sqrt ρ) (Z c) P)
    (hcont : ∀ c ω, Continuous fun t => Z c t ω)
    (hindep : iIndepFun (fun c ω => fun t => Z c t ω) P) :
    let normalTail : ℝ → ℝ := fun T => (gaussianReal 0 1).real (Set.Ioi T)
    let genomeWideExceedance : ℝ → ℝ := fun T =>
      ((C : ℝ) + 2 * ρ * (∑ c, L c) * T ^ 2) * normalTail T
    Tendsto (fun T : ℝ =>
        P.real {ω | ∃ c, ∃ t : ℝ≥0, (t : ℝ) ≤ L c ∧ T ≤ Z c t ω} / genomeWideExceedance T)
      atTop (𝓝 1)

end WantedExt.Biology.PedigreePeelingLinkageThresholdsWanted
