# Pushing probability measures forward along an embedding

Let $X$ and $Y$ be separable metrizable spaces and let $\varphi : X \to Y$ be an embedding, that is, a homeomorphism of $X$ onto the subspace $\varphi(X)$ of $Y$. Give the sets $\mathcal P(\cdot)$ of [probability measures](../../../Probability/foundations/probability-measures/is-probability-measure.md) on the [Borel σ-algebra](../../measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md) the *weak topology*: the weakest topology for which $p \mapsto \int f \, dp$ is continuous for every bounded continuous real function $f$. Mathlib defines this topology by testing against bounded continuous functions with values in $[0, \infty)$; by `MeasureTheory.ProbabilityMeasure.tendsto_iff_forall_integral_tendsto`, stated for a topological space with a σ-algebra containing the open sets, convergence in it along any filter is convergence of $\int f \, dp$ for every bounded continuous real $f$, so the two descriptions give the same topology. Then the map $\psi : \mathcal P(X) \to \mathcal P(Y)$, $\psi(p)(B) = p(\varphi^{-1}(B))$ for Borel $B \subseteq Y$, is an embedding.

Mathlib proves a special case for finite measures: pushing forward along a closed embedding into a normal space is an embedding (`MeasureTheory.FiniteMeasure.Topology.IsClosedEmbedding.isEmbedding_map_finiteMeasure`). This page needs neither a closed image nor finite measures in place of probability measures.

## Depends on

- [Probability measure](../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Borel σ-algebra](../../measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Separable space](../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md)

## Proof depends on

- [Change of variables formula for expected values](../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/change-of-variables/expectation-change-of-variables.md)
- [Dynkin's π–λ theorem](../../measurable-spaces/pi-systems-and-the-theorem/dynkin-s-pi-lambda-theorem/induction-on-inter.md)
- [Portmanteau: lower bound on open sets](portmanteau-lower-bound-on-open-sets.md)
- [Portmanteau: weak convergence from lower bounds on open sets](portmanteau-converse-from-open-sets.md)
- [Probability measures on a separable space form a metrizable space](probability-measures-on-a-separable-space-are-metrizable.md)

## Proof

1. *$\psi(p)$ is a probability measure.* $\varphi$ is continuous, hence Borel measurable, so $\psi(p)$ is the law of $\varphi$ under $p$.
2. *Injectivity.* Let $\psi(p_1) = \psi(p_2)$. For open $G \subseteq X$, $\varphi(G)$ is open in $\varphi(X)$, so $\varphi(G) = \varphi(X) \cap B$ for some open $B \subseteq Y$, and $\varphi^{-1}(B) = G$; hence $p_1(G) = \psi(p_1)(B) = \psi(p_2)(B) = p_2(G)$. The open sets form a π-system generating the Borel σ-algebra of $X$, and the class of Borel sets $A$ with $p_1(A) = p_2(A)$ contains $\emptyset$ and the open sets, is closed under complements because $p_1(X) = p_2(X) = 1$, and is closed under countable disjoint unions by countable additivity. By Dynkin's π–λ theorem, $p_1 = p_2$.
3. *Continuity.* For bounded continuous $g : Y \to \mathbb R$, the change of variables formula gives $\int g \, d\psi(p) = \int g \circ \varphi \, dp$, and $g \circ \varphi$ is bounded and continuous on $X$. So $p \mapsto \int g \, d\psi(p)$ is continuous for every such $g$, which is the continuity of $\psi$ into the weak topology.
4. *Continuity of the inverse on the image.* Fix $p \in \mathcal P(X)$ and let $L$ be the filter on $\mathcal P(X)$ obtained by pulling back the neighbourhood filter of $\psi(p)$ along $\psi$; it is countably generated because that neighbourhood filter is: $\mathcal P(Y)$ is metrizable by the linked Mathlib statement, since $Y$ is separable and metrizable, and the balls of radius $1/n$ about $\psi(p)$ for a compatible metric generate its neighbourhood filter. Along $L$, $\psi(q) \to \psi(p)$. For open $G \subseteq X$ choose open $B$ with $\varphi^{-1}(B) = G$ as in step 2; the portmanteau lower bound on the open set $B$, whose approximation hypothesis holds on $Y$ with $f_n(y) = \max(0, 1 - n\, d(y, F))$ for a metric $d$ inducing the topology of $Y$, gives $\liminf_L q(G) = \liminf_L \psi(q)(B) \ge \psi(p)(B) = p(G)$. By the converse portmanteau statement, $q \to p$ along $L$, that is, $\psi^{-1}$ is continuous at $\psi(p)$ on $\psi(\mathcal P(X))$.

## Sources

- D. P. Bertsekas and S. E. Shreve, *Stochastic Optimal Control: The Discrete Time Case*, Academic Press, 1978 (republished by Athena Scientific, 1996), <https://web.mit.edu/dimitrib/www/soc.html>: Section 7.4, Lemma 7.10 and its proof (book p. 131), stated there with sequences.
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842, closed embeddings and finite measures: `MeasureTheory.FiniteMeasure.Topology.IsClosedEmbedding.isEmbedding_map_finiteMeasure`, in `Mathlib.MeasureTheory.Measure.FiniteMeasure`.
