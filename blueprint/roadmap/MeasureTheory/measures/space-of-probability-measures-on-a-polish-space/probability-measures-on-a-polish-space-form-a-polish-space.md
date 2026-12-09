# Probability measures on a Polish space form a Polish space

Let $X$ be a Polish space, that is, a separable topological space whose topology is induced by a complete metric. Give the sets $\mathcal P(\cdot)$ of [probability measures](../../../Probability/foundations/probability-measures/is-probability-measure.md) on the [Borel σ-algebra](../../measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md) the *weak topology*: the weakest topology for which $p \mapsto \int f \, dp$ is continuous for every bounded continuous real function $f$. Mathlib defines this topology by testing against bounded continuous functions with values in $[0, \infty)$; by `MeasureTheory.ProbabilityMeasure.tendsto_iff_forall_integral_tendsto`, stated for a topological space with a σ-algebra containing the open sets, convergence in it along any filter is convergence of $\int f \, dp$ for every bounded continuous real $f$, so the two descriptions give the same topology. Then $\mathcal P(X)$ is a Polish space.

## Depends on

- [Borel σ-algebra](../../measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Probability measure](../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Separable space](../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md)

## Proof depends on

- [Embedding a separable metric space into the Hilbert cube](../../../SetTheory/descriptive-set-theory/polish-subspaces-and-embeddings-into-the-hilbert-cube/embedding-into-the-hilbert-cube.md)
- [Completely metrizable subspaces are countable intersections of open sets](../../../SetTheory/descriptive-set-theory/polish-subspaces-and-embeddings-into-the-hilbert-cube/completely-metrizable-subspaces-are-g-delta.md)
- [Countable intersections of open subsets of a Polish space are Polish](../../../SetTheory/descriptive-set-theory/polish-subspaces-and-embeddings-into-the-hilbert-cube/g-delta-subsets-of-polish-spaces-are-polish.md)
- [Pushing probability measures forward along an embedding](pushforward-along-an-embedding-is-an-embedding.md)
- [Portmanteau: upper bound on closed sets](portmanteau-upper-bound-on-closed-sets.md)
- [Probability measures on a separable metrizable space form a separable metrizable space](probability-measures-on-a-separable-metrizable-space.md)
- [Prokhorov's theorem on a Polish space](../../../Probability/convergence-of-measures/prokhorov-theorem-on-a-polish-space.md)
- [Compact iff complete and totally bounded](../../../Topology/uniform-spaces/compact-iff-complete-totally-bounded.md)

## Proof

Let $\mathcal H = [0, 1]^{\mathbb N}$ be the Hilbert cube, a compact metrizable space.

1. *Embedding.* Choose a metric on $X$ inducing its topology and an embedding $\varphi : X \to \mathcal H$. Since $X$ is completely metrizable and $\varphi$ is a homeomorphism onto $\varphi(X)$, the subspace $\varphi(X)$ is completely metrizable, so $\varphi(X) = \bigcap_n G_n$ for open $G_n \subseteq \mathcal H$. In particular $\varphi(X)$ is a Borel subset of $\mathcal H$.
2. *The pushforward.* By the pushforward page, $\psi : \mathcal P(X) \to \mathcal P(\mathcal H)$, $\psi(p) = p \circ \varphi^{-1}$, is a homeomorphism onto its image $M = \psi(\mathcal P(X))$.
3. *Full-mass description of the image.*

    $$M = \{q \in \mathcal P(\mathcal H) : q(\mathcal H \setminus \varphi(X)) = 0\}.$$

    - If $q = \psi(p)$, then

        $$q(\mathcal H \setminus \varphi(X)) = p(\varphi^{-1}(\mathcal H \setminus \varphi(X))) = p(\emptyset) = 0.$$

    - Conversely let $q(\mathcal H \setminus \varphi(X)) = 0$. For Borel $A \subseteq X$, $\varphi(A)$ is a Borel subset of the subspace $\varphi(X)$, because $\varphi$ is a homeomorphism onto $\varphi(X)$; Borel subsets of the subspace are the sets $B \cap \varphi(X)$ with $B$ Borel in $\mathcal H$, and these are Borel in $\mathcal H$ because $\varphi(X)$ is. Put $p(A) = q(\varphi(A))$. Since $\varphi$ is injective, it maps disjoint sets to disjoint sets, so $p$ is countably additive, and $p(X) = q(\varphi(X)) = 1$. For Borel $B \subseteq \mathcal H$,

        $$\psi(p)(B) = q(\varphi(\varphi^{-1}(B))) = q(B \cap \varphi(X)) = q(B),$$

        since $q$ has full mass on $\varphi(X)$. So $q = \psi(p) \in M$.

4. *The image is a countable intersection of open sets.* For closed $F \subseteq \mathcal H$ and $c \in \mathbb R$, the set $\{q : q(F) \ge c\}$ is closed in $\mathcal P(\mathcal H)$: if $q_0$ is in its closure, along the filter $L$ of neighbourhoods of $q_0$ restricted to that set the identity converges to $q_0$, and the portmanteau upper bound, whose approximation hypothesis holds on the metric space $\mathcal H$ with $f_n(x) = \max(0, 1 - n\, d(x, F))$, gives $c \le \limsup_L q(F) \le q_0(F)$. Since

    $$\mathcal H \setminus \varphi(X) = \bigcup_n (\mathcal H \setminus G_n)$$

    with each $\mathcal H \setminus G_n$ closed, step 3 gives

    $$M = \bigcap_n \{q : q(\mathcal H \setminus G_n) = 0\} = \bigcap_n \bigcap_k \{q : q(\mathcal H \setminus G_n) < 1/k\},$$

    and each $\{q : q(\mathcal H \setminus G_n) < 1/k\}$ is open, the complement of a closed set of the form above.

5. *$\mathcal P(\mathcal H)$ is Polish.* $\mathcal H$ is a compact Hausdorff space, so every set of probability measures on it is tight with the compact set $\mathcal H$ itself, and Prokhorov's theorem shows that $\mathcal P(\mathcal H)$ is compact. It is metrizable by the separable-metrizable page. A compact metric space is complete and totally bounded, hence separable: the centres of finite covers by balls of radius $1/n$, over all $n$, are dense. So $\mathcal P(\mathcal H)$ is Polish.
6. *Conclusion.* By steps 4 and 5, $M$ is a countable intersection of open subsets of the Polish space $\mathcal P(\mathcal H)$, hence Polish, and $\mathcal P(X)$ is homeomorphic to $M$ by step 2.

## Sources

- D. P. Bertsekas and S. E. Shreve, *Stochastic Optimal Control: The Discrete Time Case*, Academic Press, 1978 (republished by Athena Scientific, 1996), <https://web.mit.edu/dimitrib/www/soc.html>: Section 7.4, Proposition 7.23 and its proof (book pp. 131–132), with Lemma 7.10, Proposition 7.21(d), Proposition 7.22 and Propositions 7.2 and 7.3. The source obtains the compactness of $\mathcal P(\mathcal H)$ from the Riesz representation theorem (Proposition 7.22) and states the description of the image in step 3 without the details written here.
