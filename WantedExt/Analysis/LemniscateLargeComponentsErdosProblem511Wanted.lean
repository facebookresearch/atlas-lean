/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Large components of polynomial lemniscates (Erdős Problem 511)

Erdős Problem 511: for monic `f ∈ ℂ[z]` and every `c > 1`, does `{z : |f(z)| < 1}` (in Erdős's 1961
version `{z : |f(z)| ≤ 1}`) have at most `O_c(1)` connected components of diameter `> c`,
independently of the degree?
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.CStarAlgebra.Classes

@[expose] public section

namespace MathlibExt.Analysis.LemniscateLargeComponentsErdosProblem511Wanted

/-!
Source: T. F. Bloom, Erdős Problems, Problem #511, https://www.erdosproblems.com/511 (status
DISPROVED). UnsolvedMath record UM-30006910 (`EP-511`), dataset ulamai/UnsolvedMath v1.8.0,
CC BY 4.0.

Stated for the closed lemniscate `{z : |f(z)| ≤ 1}`: erdosproblems.com/511 records that Erdős's 1961
version of the question uses `≤ 1`, and that is the form Pommerenke and Huang refute; the open form
`< 1` printed on the page is not claimed. Components are counted through representatives: points of
the lemniscate in pairwise distinct components of diameter `> c`.
-/

/-- The closed lemniscate `{z : |f(z)| ≤ 1}` of a complex polynomial `f`. -/
def closedLemniscate (f : Polynomial ℂ) : Set ℂ :=
  {z | ‖f.eval z‖ ≤ 1}

/-- Erdős Problem 511, in Erdős's 1961 form: for every `c > 1` there is `K` such that for every
monic `f ∈ ℂ[z]` (of any degree) the closed lemniscate `{|f| ≤ 1}` has at most `K` connected
components of diameter `> c`. Components are counted through representatives: points in pairwise
distinct components, each of diameter `> c`, number at most `K`. -/
def boundedLargeLemniscateComponents : Prop :=
  ∀ c : ℝ, 1 < c → ∃ K : ℕ, ∀ f : Polynomial ℂ, f.Monic → ∀ S : Finset ℂ,
    (∀ z ∈ S, z ∈ closedLemniscate f) →
    (∀ z ∈ S, ∀ w ∈ S, z ≠ w →
      connectedComponentIn (closedLemniscate f) z ≠ connectedComponentIn (closedLemniscate f) w) →
    (∀ z ∈ S, c < Metric.diam (connectedComponentIn (closedLemniscate f) z)) →
    S.card ≤ K

/--
**Negation of Erdős Problem 511 on large components of lemniscates, as a statement.**
This is the statement that for some $c > 1$ there is no bound $K$: for every $K$ some monic
polynomial $f \in \mathbb{C}[z]$ has a closed lemniscate $\{z : |f(z)| \le 1\}$ with more than $K$
connected components of diameter $> c$.

Source claims: T. F. Bloom, *Erdős Problems*, Problem #511: "Let $f(z)\in \mathbb{C}[z]$ be a monic
polynomial of degree $n$. Is it true that, for every $c>1$, the set
$\{ z\in \mathbb{C} : \lvert f(z)\rvert< 1\}$ has at most $O_c(1)$ many connected components of
diameter $>c$ (where the implied constant is in particular independent of $n$)?" "In [Er61] Erdős
asks the weaker question given here, with the definition of the set altered so that $<1$ is replaced
by $\leq 1$." "Pommerenke [Po61] proved that the answer is no to most of these questions, by showing
that, for any $0<d<4$ and $k\geq 1$ there exist monic polynomials $f\in \mathbb{C}[x]$ such that
$\{z: \lvert f(z)\rvert\leq 1\}$ has at least $k$ connected components of diameter $\geq d$." "This
was independently proved by Huang [Hu25] (unaware of the previous work of Pommerenke). Pólya [Po28]
showed that $4$ is the best possible here, in that no connected component can have diameter $>4$."
L. Huang, abstract: "We prove that for every $0 < c < 4$ and every $N \in \mathbb{N}$ there exists a
monic polynomial $p(z) = z^n + a_{n-1} z^{n-1} + \dots + a_0$ such that the set
$\{z \in \mathbb{C} : |p(z)| \leq 1\}$ has at least $N$ connected components with diameter at least
$c$."

Source: Ch. Pommerenke, On metric properties of complex polynomials, Michigan Math. J. 8 (1961),
97–115, as recorded in T. F. Bloom, *Erdős Problems*, Problem #511, resolution note,
<https://www.erdosproblems.com/511>; independently L. Huang, Many lemniscates with large diameter,
arXiv:2509.11597v2, abstract. The source is a preprint; no published version is listed. The step
from components of diameter at least $d$, for some $d$ with $c < d < 4$, to components of diameter
$> c$ is not stated in these sources.
-/
public theorem_wanted boundedLargeLemniscateComponents_refuted : ¬ boundedLargeLemniscateComponents

end MathlibExt.Analysis.LemniscateLargeComponentsErdosProblem511Wanted
