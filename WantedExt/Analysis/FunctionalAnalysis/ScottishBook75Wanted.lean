/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.Algebra.Module.Multilinear.Basic

@[expose] public section

namespace MathlibExt.Analysis.FunctionalAnalysis.ScottishBook75Wanted

/-- **Scottish Book Problem 75 (Mazur), general Banach-space form.** The claim that for every real
Banach space $E$, every set $R \subseteq E$, every continuous polynomial $W : E \to \mathbb{R}$
and every real $\alpha \ne 0$ the following holds: if for some $\varepsilon > 0$ the values
$|W(x)|$ are bounded on the open $\varepsilon$-neighbourhood of $R$, that is, for the $x \in E$
with $\operatorname{dist}(x, r) < \varepsilon$ for some $r \in R$, then for some $\delta > 0$
the values $|W(x)|$ are bounded on the open $\delta$-neighbourhood of the scaled set
$\alpha R = \{\alpha r : r \in R\}$.

A continuous polynomial of degree at most $n$ is given as a finite sum of diagonals of continuous
multilinear forms, $W(x) = \sum_{j=0}^{n} P_j(x, \dots, x)$ with $P_j$ a continuous $j$-linear
form on $E$, the $j = 0$ term being the constant term. Over $\mathbb{R}$ every continuous
polynomial has this form, by polarization, and every such sum is a continuous polynomial, so the
claim covers every finite degree.

The claim holds for every homogeneous $W$ of degree $d$, since the identity
$W(\alpha x) = \alpha^d W(x)$ transports a bound on the $\varepsilon$-neighbourhood of $R$ to the
$|\alpha| \varepsilon$-neighbourhood of $\alpha R$; the counterexample of Plichko and Zagorodnyuk
(J. Math. Anal. Appl. 220 (1998), Proposition 6) is an inhomogeneous polynomial of degree two.

Source: S. Mazur, Problem 75 of the Scottish Book (1935), in Ulam's translation as quoted by
V. Pestov, "Two 1935 questions of Mazur about polynomials in Banach spaces: a counter-example",
1997, arXiv:funct-an/9705002, Section 1. -/
def ScottishBookProblem75Claim : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (R : Set E) (n : ℕ)
    (P : (j : Fin (n + 1)) →
      ContinuousMultilinearMap ℝ (fun _ : Fin (j : ℕ) => E) ℝ)
    (α : ℝ), α ≠ 0 →
    (∃ ε : ℝ, 0 < ε ∧ ∃ C : ℝ,
      ∀ x : E, (∃ r ∈ R, dist x r < ε) → |∑ j, P j (fun _ => x)| ≤ C) →
    ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ,
      ∀ x : E, (∃ r ∈ R, dist x (α • r) < δ) → |∑ j, P j (fun _ => x)| ≤ C

/--
**Mazur's Scottish Book Problem 75 fails in general Banach spaces.** The Scottish Book Problem 75
claim is false: there are a real Banach space $E$, a set $R \subseteq E$, a continuous polynomial
$W(x) = \sum_{j=0}^{n} P_j(x, \dots, x)$ on $E$, with $P_j$ a continuous $j$-linear form, and a
real $\alpha \ne 0$ such that the values $|W(x)|$ are bounded on some open
$\varepsilon$-neighbourhood of $R$ with $\varepsilon > 0$ but unbounded on every open
$\delta$-neighbourhood of $\alpha R = \{\alpha r : r \in R\}$ with $\delta > 0$.

Source: S. Mazur, Problem 75 of the Scottish Book; refuted by A. Plichko and A. Zagorodnyuk,
"On automatic continuity and three problems of 'The Scottish Book' concerning the boundedness of
polynomial functionals", J. Math. Anal. Appl. 220 (1998), 477–494, Section 3, Proposition 6,
p. 487, https://doi.org/10.1006/jmaa.1997.5826: for a minimal sequence $(x_m)$ in a normed space
there are numbers $a_m > 0$ and a continuous polynomial of degree two that is bounded on the
neighbourhood of radius $1$ of $M = \{a_m x_m\}$ but unbounded on $aM$ whenever $a \ne a^2$.
V. Pestov's preprint "Two 1935 questions of Mazur about polynomials in Banach spaces:
a counter-example" (1997, arXiv:funct-an/9705002, Sections 2–3), which Plichko and Zagorodnyuk
cite, reports a counterexample of degree two on $\ell^2$ with $a = 1/2$. In the Euclidean case
the statement is true, per typescript Ad 75.
-/
theorem_wanted mazur75_refuted : ¬ ScottishBookProblem75Claim

end MathlibExt.Analysis.FunctionalAnalysis.ScottishBook75Wanted
