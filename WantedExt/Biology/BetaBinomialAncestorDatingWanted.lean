/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Quantile
public import Domains.Biology.CancerGenomics.BetaBinomialAncestorDating

/-!
# Beta-binomial dating of a last common ancestor cell

Quantile and highest-density intervals for the ancestor age, using the posterior laws from
`Domains.Biology.CancerGenomics.BetaBinomialAncestorDating`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
open Domains.Biology.CancerGenomics.BetaBinomialAncestorDating

namespace WantedExt.Biology.BetaBinomialAncestorDatingWanted

/-- A highest-density region of mass $\gamma$. For a measure $\mu$ on $\mathbb{R}$, a function
$f : \mathbb{R} \to \mathbb{R}$, a real number $\gamma$ and a set $s \subseteq \mathbb{R}$, it says
that $f \ge 0$ everywhere and $\mu(A) = \int_A f(x)\,dx$ for every Borel set $A$ (so $f$ is a
Lebesgue density of $\mu$), that $s$ is a Borel set with $\mu(s) = \max(\gamma, 0)$ (so
$\mu(s) = 0$ when $\gamma \le 0$), and that for almost every $x \in s$, $f(y) \le f(x)$ for almost
every $y \notin s$, both for Lebesgue measure. -/
def IsHighestDensityRegion (μ : Measure ℝ) (density : ℝ → ℝ) (γ : ℝ) (s : Set ℝ) : Prop :=
  (∀ x, 0 ≤ density x) ∧ μ = volume.withDensity (fun x => ENNReal.ofReal (density x)) ∧
    MeasurableSet s ∧ μ s = ENNReal.ofReal γ ∧
    ∀ᵐ x ∂volume.restrict s, ∀ᵐ y ∂volume.restrict sᶜ, density y ≤ density x

/-- **Quantile credible intervals for the ancestor's birth age.** Let $a, b > 0$, let
$n_j \le n_k$ be natural numbers and let $t_k > 0$. The posterior law of the birth age
$t_j = t_k r$ is the law of $t_k r$ under the posterior of $r$: the prior $\mathrm{Beta}(a, b)$
conditioned on the event that a count, $\mathrm{Binomial}(n_k, r)$ given $r$, equals $n_j$. Let
$F$ be the distribution function of $\mathrm{Beta}(a + n_j, b + n_k - n_j)$ and
$Q(u) = \inf \lbrace x \in \mathbb{R} : u \le F(x) \rbrace$ for $0 < u < 1$. Then for all
$0 < p \le q < 1$, the posterior law of $t_j$ gives $[t_k Q(p), t_k Q(q)]$ mass $q - p$, and the
posterior law of $t_k - t_j$ gives $[t_k (1 - Q(q)), t_k (1 - Q(p))]$ mass $q - p$. Both masses
are $0$ when $p = q$, and $n_k = 0$ is allowed.

Sources: S. I. Labidi-Galy et al., “High grade serous ovarian carcinomas originate in the
fallopian tube”, Nature Communications 8 (2017), 1093, Results, “Evolutionary timeline of
ovarian cancer development”, and Methods, “Estimating an evolutionary timeline”,
https://doi.org/10.1038/s41467-017-00962-1, construct highest-posterior-density intervals from
this posterior; S. Jones et al., “Comparative lesion sequencing provides insights into tumor
evolution”, PNAS 105 (2008), 4283–4288, https://doi.org/10.1073/pnas.0712345105. The sources do
not prove the masses of quantile intervals. -/
public theorem_wanted agePosterior_cdfQuantile_Icc {a b tk : ℝ} {nk nj : ℕ}
    (ha : 0 < a) (hb : 0 < b) (htk : 0 < tk) (hcounts : nj ≤ nk)
    {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) (hq : q < 1) :
    agePosterior tk a b nk nj
        (Icc (tk * cdfQuantile (betaMeasure (a + nj) (b + nk - nj)) p)
          (tk * cdfQuantile (betaMeasure (a + nj) (b + nk - nj)) q)) = ENNReal.ofReal (q - p) ∧
    agePosterior tk a b nk nj
        {x | tk - x ∈ Icc (tk * (1 - cdfQuantile (betaMeasure (a + nj) (b + nk - nj)) q))
          (tk * (1 - cdfQuantile (betaMeasure (a + nj) (b + nk - nj)) p))} =
      ENNReal.ofReal (q - p)

/-- **Highest-density intervals for the ancestor's birth age.** Let $a, b > 0$, let $n_j \le n_k$ be
natural numbers ($n_j = 0$ and $n_k = 0$ included) and let $t_k > 0$, and let the posterior law of
the birth age $t_j = t_k r$ be the law of $t_k r$ under the posterior of $r$: the prior
$\mathrm{Beta}(a, b)$ conditioned on the event that a count, $\mathrm{Binomial}(n_k, r)$ given $r$,
equals $n_j$. Write $\alpha = a + n_j$ and $\beta = b + n_k - n_j$, suppose that $\alpha \ge 1$ or
$\beta \ge 1$, and let $g(u) = u^{\alpha - 1} (1 - u)^{\beta - 1} / B(\alpha, \beta)$ for
$0 < u < 1$ and $g(u) = 0$ otherwise, where $B$ is the beta function. Then for every
$\gamma \in (0, 1)$ there are $0 \le L \le U \le t_k$ such that $[L, U]$ is a highest-density region
of mass $\gamma$ for the posterior law of $t_j$ with density $x \mapsto g(x / t_k) / t_k$, and there
are $0 \le L' \le U' \le t_k$ such that $[L', U']$ is one for the posterior law of $t_k - t_j$ with
density $x \mapsto g(1 - x / t_k) / t_k$. Here a highest-density region of mass $\gamma$ for a law
$\mu$ with density $f$ is a Borel set $s$ with $\mu(s) = \gamma$, where $f \ge 0$ is a Lebesgue
density of $\mu$, such that for almost every $x \in s$, $f(y) \le f(x)$ for almost every
$y \notin s$.

Sources: S. I. Labidi-Galy et al., “High grade serous ovarian carcinomas originate in the
fallopian tube”, Nature Communications 8 (2017), 1093, Results, “Evolutionary timeline of
ovarian cancer development”, and Methods, “Estimating an evolutionary timeline”,
https://doi.org/10.1038/s41467-017-00962-1, construct 90% highest-posterior-density intervals
for the prior $\mathrm{Beta}(34, 1.6)$ and report 90% credible intervals for $t_k - t_j$ under
three other priors; S. Jones et al., “Comparative lesion sequencing provides insights into tumor
evolution”, PNAS 105 (2008), 4283–4288, https://doi.org/10.1073/pnas.0712345105. The sources do
not prove that highest-density intervals exist, nor treat masses other than 90%. -/
public theorem_wanted exists_isHighestDensityRegion_agePosterior {a b tk : ℝ} {nk nj : ℕ}
    (ha : 0 < a) (hb : 0 < b) (htk : 0 < tk) (hcounts : nj ≤ nk)
    (hshape : 1 ≤ a + nj ∨ 1 ≤ b + nk - nj) {γ : ℝ} (hγ : γ ∈ Ioo 0 1) :
    (∃ L U : ℝ, 0 ≤ L ∧ L ≤ U ∧ U ≤ tk ∧
      IsHighestDensityRegion (agePosterior tk a b nk nj)
        (fun x => betaPDFReal (a + nj) (b + nk - nj) (x / tk) / tk) γ (Icc L U)) ∧
    (∃ L U : ℝ, 0 ≤ L ∧ L ≤ U ∧ U ≤ tk ∧
      IsHighestDensityRegion ((agePosterior tk a b nk nj).map (fun x => tk - x))
        (fun x => betaPDFReal (a + nj) (b + nk - nj) (1 - x / tk) / tk) γ (Icc L U))

end WantedExt.Biology.BetaBinomialAncestorDatingWanted
