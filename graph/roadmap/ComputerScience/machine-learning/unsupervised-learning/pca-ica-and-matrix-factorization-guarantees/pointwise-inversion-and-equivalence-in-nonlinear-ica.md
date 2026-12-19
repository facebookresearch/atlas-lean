# Pointwise inversion and equivalence in nonlinear ICA

Let $X$ be a random vector with Borel density $p$ on $\mathbb R^n$, $n\ge 1$, positive on a nonempty open convex set $U$ and zero off $U$. Write $p_k$ for the marginal obtained by integrating out the last $n-k$ variables of $p$, with $p_n=p$ and $p_0=1$ on the empty tuple. Use $x_{<k}=(x_1,\ldots,x_{k-1})$ and put

$$
U_0=\lbrace x\in U:0<p_{k-1}(x_{<k})<\infty\text{ for }1\le k\le n\rbrace.
$$

The pointwise version of the Darmois transform to investigate on $U_0$ is

$$
g_k(x)=\frac{\int_{-\infty}^{x_k} p_k(x_{<k},t)\,dt}{p_{k-1}(x_{<k})}.
$$

For nonlinear independent component analysis (ICA), consider maps to $Q=(0,1)^n$ that yield independent uniform coordinates. Two such maps are equivalent if one is obtained from the other by permuting outputs and applying a separate bijection of $(0,1)$ to each output. A signed permutation matrix has one nonzero entry in each row and column, each such entry $1$ or $-1$.

## Expansion

- Establish that $U_0$ is Borel of full probability and that each slice $t\mapsto p_k(x_{<k},t)$ is integrable for $x\in U_0$.
- Show that the displayed map is Borel and injective from $U_0$ into $Q$ and gives the Darmois transform almost surely.
- For bounded $U$ and $p|_U$ extending continuously to its closure, establish $U_0=U$ and the homeomorphism property of $g:U\to Q$.
- For $n\ge 2$, distinguish $A_R\circ g$ from $g$ up to equivalence whenever the orthogonal matrix $R$ is not a signed permutation matrix, and exhibit infinitely many pairwise inequivalent solutions.
- For $n=1$, determine uniqueness up to reflection $u\mapsto 1-u$ among strictly monotone maps from $U$ to $(0,1)$ carrying the input law to the uniform law.

## Depends on

- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Probability density function of a random variable](../../../../Probability/distributions/distribution-functions/probability-density-functions/pdf.md)
- [Borel σ-algebra](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Measurable function](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [Topological space](../../../../Topology/topological-spaces/topological-space.md)
- [Convex set](../../../../Geometry/convex-geometry/convex-set.md)
- [Marginal Fst](../../../../Probability/distributions/distribution-functions/probability-density-functions/marginal-fst.md)
- [Good Set](../../../../Probability/distributions/distribution-functions/probability-density-functions/good-set.md)
- [Cond Density](../../../../Probability/distributions/distribution-functions/probability-density-functions/cond-density.md)
- [Regular conditional distribution (kernel form)](../../../../Probability/foundations/regular-conditional-distributions/is-regular-conditional-distribution.md)
- [Darmois transform by successive conditional distribution functions](darmois-conditional-cdf-transform.md)
- [Independence of σ-fields, random variables and events](../../../../Probability/foundations/independent-events-and-random-variables/independence/independence-sigma-fields.md)
- [Lebesgue measure on $(0,1)$](../../../../MeasureTheory/lp-spaces/weak-convergence-in-lp-spaces/bounded-almost-everywhere-convergent-sequences/i01.md)
- [Almost everywhere](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)
- [Bijective function](../../../../SetTheory/sets-functions-relations/functions-composition-and-inverses/bijective-function.md)
- [Homeomorphism](../../../../Topology/topological-spaces/homeomorphism.md)
- [Gaussian rotations of uniform components](gaussian-rotations-of-uniform-components.md)

## Proof depends on

- [Ae mem good Set](../../../../Probability/distributions/distribution-functions/probability-density-functions/ae-mem-good-set.md)
- [Cond Distrib ae eq with Density cond Density](../../../../Probability/distributions/distribution-functions/probability-density-functions/cond-distrib-ae-eq-with-density-cond-den.md)
- [Cdf with Density eq](../../../../Probability/distributions/distribution-functions/probability-density-functions/cdf-with-density-eq.md)
- [The Darmois transform gives independent uniform components](independent-uniforms-by-the-darmois-transform.md)
- [Infinitely many uniformity-preserving maps that mix every coordinate](infinitely-many-mixing-maps-of-the-unit-cube.md)

## Sources

- L. Gresele, J. von Kügelgen, V. Stimper, B. Schölkopf and M. Besserve, [*Independent mechanism analysis, a new concept?*](https://proceedings.neurips.cc/paper/2021/file/edc27f139c3b4e4bb29d1cdbc45663f9-Paper.pdf), NeurIPS 2021, §2.1, Definitions 2.2–2.3, (3)–(4), p. 3, for permutation and componentwise ambiguity and the conditional CDF construction; Definition 2.5, (5), p. 4, for $A_R$.
- A. Hyvärinen and P. Pajunen, [*Nonlinear Independent Component Analysis: Existence and Uniqueness Results*](https://www.cs.helsinki.fi/u/ahyvarin/papers/NN99.pdf), revised submission to *Neural Networks*, 21 September 1998, §§2.1–2.2, pp. 5–8, for conditional uniformization and the distinction between componentwise changes and cube automorphisms.
- A. Hyvärinen and P. Pajunen, *Nonlinear independent component analysis: Existence and uniqueness results*, *Neural Networks* 12(3) (1999), <https://doi.org/10.1016/S0893-6080(98)00140-3>, pp. 429–439 (not read; unverified).
