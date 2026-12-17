/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.Ewens
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Dirac.Def
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.Probability.Distributions.Poisson.Basic

/-!
# Poisson approximation of the small allele counts of the Ewens sampling formula

For a sample of $n$ genes whose allelic partition follows the Ewens sampling formula with
parameter $\theta > 0$, let $C_j^{(n)}$ be the number of alleles carried by exactly $j$ genes.
This file states, as a theorem to prove, that there is a constant $c$ depending only on
$\theta$ such that, for all $1 \le b \le n$, the total variation norm of the difference between
the law of the small counts $(C_1^{(n)}, \dots, C_b^{(n)})$ and the law of independent Poisson
variables $Z_1, \dots, Z_b$ with $Z_j$ of mean $\theta / j$ is at most $c\,b/n$.

The bound is credited to Arratia, Barbour and Tavaré (1992), whose proof is reported to use the
Feller coupling that gives this file its name; the statement below does not involve the
coupling. None of the works listed under References was read for this file, so these
attributions are unverified.

## Main statements

* `tvDist_ewensSmallCountLaw_le`: the bound $c\,b/n$ on the total variation distance.

## Implementation notes

The law of the small counts and the Poisson law are written as local definitions inside the
statement. The Ewens probabilities are those of
`MathlibExt.Biology.PopulationGenetics.Ewens.ewensProb`.

## References

* R. Arratia, A. D. Barbour and S. Tavaré, *Poisson process approximations for the Ewens
  sampling formula*, Ann. Appl. Probab. 2 (1992), 519–535,
  https://doi.org/10.1214/aoap/1177005647 (not read; unverified).
* R. Arratia, A. D. Barbour and S. Tavaré, *Logarithmic Combinatorial Structures: A
  Probabilistic Approach*, European Mathematical Society, Zürich, 2003, Chapter 5
  (not read; unverified).
* S. Tavaré, *The magical Ewens sampling formula*, Bull. Lond. Math. Soc. 53 (2021),
  1563–1582, Section 4, https://doi.org/10.1112/blms.12537 (not read; unverified).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace WantedExt.Biology.EwensFellerCouplingWanted

open MathlibExt.Biology.PopulationGenetics.Ewens (ewensProb)

/-- **Poisson approximation of the small allele counts under the Ewens sampling formula, as a
statement to prove.**

Fix a real number $\theta > 0$ and write $\mathbb{N} = \{0, 1, 2, \dots\}$. For a positive
integer $n$, a partition $\lambda$ of $n$ is a finite multiset of positive integers with sum
$n$, and $a_j(\lambda)$ denotes the number of parts of $\lambda$ equal to $j$; in a sample of
$n$ genes with allelic partition $\lambda$, it is the number of alleles carried by exactly $j$
genes. The Ewens sampling formula with parameter $\theta$ gives the partition $\lambda$ of $n$
the probability
$$p_{\theta,n}(\lambda) = \frac{n!}{\theta(\theta+1)\cdots(\theta+n-1)}
  \prod_{j} \frac{(\theta/j)^{a_j(\lambda)}}{a_j(\lambda)!},$$
where the product runs over the distinct part sizes $j$ of $\lambda$.

For a positive integer $b$, equip $\mathbb{N}$ with the $\sigma$-algebra of all its subsets and
$\mathbb{N}^b$ with the product $\sigma$-algebra, and write $\delta_x$ for the unit point mass at
$x \in \mathbb{N}^b$. The law of the small allele counts is the measure
$$P_{\theta,n,b} = \sum_{\lambda} p_{\theta,n}(\lambda)\,
  \delta_{(a_1(\lambda), \dots, a_b(\lambda))}$$
on $\mathbb{N}^b$, the sum running over all partitions $\lambda$ of $n$. The Poisson law is the
product measure $Q_{\theta,b}$ on $\mathbb{N}^b$ whose $j$-th factor, for $1 \le j \le b$, is
the Poisson distribution with mean $\theta/j$, the measure on $\mathbb{N}$ that gives each $k$
the mass $e^{-\theta/j}(\theta/j)^k/k!$. For finite measures $\mu$ and $\nu$ on $\mathbb{N}^b$,
the total variation distance $\|\mu - \nu\|$ is the supremum of
$\sum_{i=1}^{m} |\mu(A_i) - \nu(A_i)|$ over all partitions of $\mathbb{N}^b$ into finitely many
measurable sets $A_1, \dots, A_m$.

The statement is that there is a real constant $c$, depending only on $\theta$, such that for
all integers $n$ and $b$ with $1 \le b \le n$,
$$\|P_{\theta,n,b} - Q_{\theta,b}\| \le \frac{c\,b}{n}.$$

Source: this bound is credited to R. Arratia, A. D. Barbour and S. Tavaré, *Poisson process
approximations for the Ewens sampling formula*, Ann. Appl. Probab. 2 (1992), 519–535,
https://doi.org/10.1214/aoap/1177005647 (not read; unverified). A restatement of it, as a
bound of order $b/n$ for $b = b_n \le n$, is credited to S. Tavaré, *The magical Ewens
sampling formula*, Bull. Lond. Math. Soc. 53 (2021), 1563–1582, equation (13),
https://doi.org/10.1112/blms.12537 (not read; unverified). Neither the normalization of the
total variation distance nor the form of the constant in those works was checked; the
statement fixes its own normalization and asserts only that some constant depending on
$\theta$ exists. -/
theorem_wanted tvDist_ewensSmallCountLaw_le (θ : ℝ≥0) (hθ : 0 < θ) :
    ∃ c : ℝ, ∀ n b : ℕ, 1 ≤ b → b ≤ n →
      let smallCounts : n.Partition → Fin b → ℕ := fun π j => π.parts.count ((j : ℕ) + 1)
      let ewensSmallCountLaw : Measure (Fin b → ℕ) :=
        ∑ π : n.Partition, ENNReal.ofReal (ewensProb (θ : ℝ) π) • Measure.dirac (smallCounts π)
      let poissonCountLaw : Measure (Fin b → ℕ) :=
        Measure.pi fun j : Fin b => poissonMeasure (θ / ((j : ℕ) + 1 : ℝ≥0))
      tvDist ewensSmallCountLaw poissonCountLaw ≤ c * (b : ℝ) / (n : ℝ)

end WantedExt.Biology.EwensFellerCouplingWanted
