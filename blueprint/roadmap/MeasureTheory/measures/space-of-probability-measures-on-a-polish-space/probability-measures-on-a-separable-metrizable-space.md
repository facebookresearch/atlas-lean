# Probability measures on a separable metrizable space form a separable metrizable space

Let $X$ be a [separable](../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md) metrizable space. Give the sets $\mathcal P(\cdot)$ of [probability measures](../../../Probability/foundations/probability-measures/is-probability-measure.md) on the [Borel σ-algebra](../../measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md) the *weak topology*: the weakest topology for which $p \mapsto \int f \, dp$ is continuous for every bounded continuous real function $f$. Mathlib defines this topology by testing against bounded continuous functions with values in $[0, \infty)$; by `MeasureTheory.ProbabilityMeasure.tendsto_iff_forall_integral_tendsto`, stated for a topological space with a σ-algebra containing the open sets, convergence in it along any filter is convergence of $\int f \, dp$ for every bounded continuous real $f$, so the two descriptions give the same topology. Then $\mathcal P(X)$ is separable and metrizable.

## Depends on

- [Separable space](../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md)
- [Borel σ-algebra](../../measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Probability measure](../../../Probability/foundations/probability-measures/is-probability-measure.md)

## Proof depends on

- [Probability measures on a separable space form a metrizable space](probability-measures-on-a-separable-space-are-metrizable.md)
- [Embedding a separable metric space into the Hilbert cube](../../../SetTheory/descriptive-set-theory/polish-subspaces-and-embeddings-into-the-hilbert-cube/embedding-into-the-hilbert-cube.md)
- [Pushing probability measures forward along an embedding](pushforward-along-an-embedding-is-an-embedding.md)
- [Prokhorov's theorem on a Polish space](../../../Probability/convergence-of-measures/prokhorov-theorem-on-a-polish-space.md)
- [Compact iff complete and totally bounded](../../../Topology/uniform-spaces/compact-iff-complete-totally-bounded.md)

## Proof

*Metrizability.* Since $X$ is separable and metrizable, $\mathcal P(X)$ is metrizable by the linked Mathlib statement, applied with the Borel σ-algebra of $X$.

*Separability.*

1. Choose a metric on $X$ inducing its topology and an embedding $\varphi : X \to \mathcal H = [0, 1]^{\mathbb N}$ into the Hilbert cube.
2. By the pushforward page, $\psi : \mathcal P(X) \to \mathcal P(\mathcal H)$ is an embedding.
3. $\mathcal H$ is a compact Hausdorff space, so every set of probability measures on it is tight with the compact set $\mathcal H$ itself, and Prokhorov's theorem makes $\mathcal P(\mathcal H)$ equal to its own compact closure: $\mathcal P(\mathcal H)$ is compact.
4. $\mathcal P(\mathcal H)$ is metrizable, by the same Mathlib statement for the separable metrizable space $\mathcal H$. A compact metric space is totally bounded, so for each $n$ finitely many balls of radius $1/n$ cover it, and their centres over all $n$ form a countable dense set. Subspaces of separable metric spaces are separable, so $\psi(\mathcal P(X))$, and with it $\mathcal P(X)$, is separable.

The source proof instead embeds $\mathcal P(X)$ into $\mathbb R^{\mathbb N}$ through the integrals of countably many bounded uniformly continuous functions (Proposition 7.19).

## Sources

- D. P. Bertsekas and S. E. Shreve, *Stochastic Optimal Control: The Discrete Time Case*, Academic Press, 1978 (republished by Athena Scientific, 1996), <https://web.mit.edu/dimitrib/www/soc.html>: Section 7.4, Proposition 7.20 (book pp. 127–128); the route above through the Hilbert cube follows Lemma 7.10 and the compactness of $\mathcal P(\mathcal H)$ used in Proposition 7.23.
