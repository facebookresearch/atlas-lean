# Equivalence of the LWF chain graph Markov properties

For positive laws on a chain graph under the Lauritzen–Wermuth–Frydenberg reading, the global chain-graph Markov property, defined by separation in moralized anterior graphs, is equivalent to factorization over chain components.

**Theorem (LWF chain graph Markov properties).** Let $G$ be a chain graph on a finite set $V$ (no partially directed cycles) with chain components $\tau\in\mathcal T$, the connected components of $G$ after removing directed edges, and let $P$ have a strictly positive probability mass function $p$ on $\prod_v\mathcal X_v$. For $A\subseteq V$ let $\operatorname{An}(A)$ be the smallest anterior set containing $A$: the set of vertices from which some vertex of $A$ is reached by a path whose edges are undirected or directed forward. For the moral graph $H^m$ of a chain graph $H$, complete the parent set $\operatorname{pa}_H(\tau)$ of every chain component $\tau$ of $H$ (join every two parents of the same component, whether or not they share a child), then drop directions. The following are equivalent:

1. (factorization) $p(x)=\prod_{\tau\in\mathcal T}p(x_\tau\mid x_{\operatorname{pa}(\tau)})$, and each $p(x_\tau\mid x_{\operatorname{pa}(\tau)})$, as a function of $x_{\tau\cup\operatorname{pa}(\tau)}$, factorizes over the complete subsets of the undirected graph on $\tau\cup\operatorname{pa}(\tau)$ formed by the undirected edges of $\tau$, the directed edges from $\operatorname{pa}(\tau)$ to $\tau$ made undirected, and all pairs within $\operatorname{pa}(\tau)$;
2. (global) for pairwise disjoint $A,B,C\subseteq V$, if $C$ separates $A$ from $B$ in $(G_{\operatorname{An}(A\cup B\cup C)})^m$, then $X_A\perp\!\!\!\perp X_B\mid X_C$.

DAGs (all components singletons) and undirected graphs (one component) are the special cases.

## Expansion

Positivity and the Hammersley–Clifford theorem identify factorization within each component, as in item 1, with the undirected Markov property of the corresponding moralized component graph; recursive factorization over components then gives the moralization criterion on anterior sets, exactly as for DAGs. Frydenberg also proved equivalence with pairwise and local formulations, which require explicit anterior and boundary sets and are not stated here. A good expansion adds pages for chain components, anterior sets, the moral graph of a chain graph, and the component-wise Hammersley–Clifford step.

## Depends on

- [Moralization criterion](../the-moralization-criterion-for-d-separation/d-separated-iff-separated-by-moral-graph.md)
- [Hammersley–Clifford: positive weights factorize exactly when they are pairwise Markov](../hammersley-clifford-positive-markov-weights-fact/gibbs-factorization-iff-pairwise-markov.md)
- [The global Markov property](../../probabilistic-graphical-models/bayesian-networks/cond-indep-of-d-separated.md)

## Proof depends on

- [Moralization criterion](../the-moralization-criterion-for-d-separation/d-separated-iff-separated-by-moral-graph.md)
- [Hammersley–Clifford: positive weights factorize exactly when they are pairwise Markov](../hammersley-clifford-positive-markov-weights-fact/gibbs-factorization-iff-pairwise-markov.md)
- [The global Markov property](../../probabilistic-graphical-models/bayesian-networks/cond-indep-of-d-separated.md)
- [Intersection property of conditional independence for positive distributions](../graphoid-axioms-and-decomposable-models/intersection-property-for-positive-distributions.md)

## Sources

- S. L. Lauritzen, N. Wermuth, *Graphical models for associations between variables, some of which are qualitative and some quantitative*, The Annals of Statistics 17(1):31-57, 1989. Sections 2-3 (chain graph Markov properties). <https://doi.org/10.1214/aos/1176347003>
- S. L. Lauritzen, *Graphical Models*, Oxford Statistical Science Series 17, Clarendon Press, Oxford, 1996. Section 3.2.3 (chain graphs; Frydenberg's equivalence theorem). <https://doi.org/10.1093/oso/9780198522195.001.0001>
