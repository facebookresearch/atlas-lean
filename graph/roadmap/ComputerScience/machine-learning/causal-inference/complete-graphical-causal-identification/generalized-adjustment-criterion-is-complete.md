# The generalized adjustment criterion is sound and complete for covariate adjustment

Covariate adjustment for a set Z identifies a causal effect in every model of a DAG exactly when Z satisfies the adjustment criterion; generalized versions characterize adjustment in CPDAGs, MAGs and PAGs under amenability.

**Theorem (adjustment criterion).** Let $G$ be a causal DAG over $V$ with finite value sets of at least two elements, interpreted through causal Bayesian networks with positive laws, and let $X,Y,Z\subseteq V$ be pairwise disjoint with $X,Y\neq\varnothing$. A *proper causal path* from $X$ to $Y$ is a directed path from a vertex of $X$ to a vertex of $Y$ whose only vertex in $X$ is its first. Let $\operatorname{forb}(X,Y)$ consist of all descendants (reflexively, including $w$ itself) of vertices $w\notin X$ that lie on a proper causal path. Then

$$
P(y\mid\mathrm{do}(x))=\sum_{z}P(y\mid x,z)\,P(z)
$$

holds for every such model if and only if (i) $Z\cap\operatorname{forb}(X,Y)=\varnothing$ and (ii) every proper non-causal path from $X$ to $Y$ (a path from $X$ to $Y$ whose only vertex in $X$ is its first and which is not a directed path) is blocked by $Z$. For a CPDAG, MAG or PAG $\mathcal G$, the generalized adjustment criterion of Perković et al. characterizes sets valid in every DAG or MAG represented by $\mathcal G$: $\mathcal G$ must be adjustment amenable relative to $(X,Y)$ (every *proper* possibly causal path from $X$ to $Y$ starts with a visible directed edge out of $X$); $Z$ must avoid $\operatorname{forb}(X,Y,\mathcal G)$, the set of possible descendants (reflexively, each vertex being its own possible descendant) of vertices $w\notin X$ lying on a proper possibly causal path from $X$ to $Y$; and $Z$ must block every proper definite-status non-causal path from $X$ to $Y$.

## Expansion

In the DAG case, sufficiency reduces to d-separation in the proper back-door graph, where the edges out of $X$ on proper causal paths are removed, together with the forbidden-set restriction, and necessity builds, for each violation, a model where the adjustment formula differs from the causal effect. The generalized criterion lifts this to equivalence classes by using possibly causal paths, visibility of edges and definite-status paths, and amenability is necessary for any valid adjustment set to exist. A good expansion adds pages for proper causal paths and the forbidden set, the reduction to the proper back-door graph, amenability and visibility in CPDAGs, MAGs and PAGs, and the counterexample constructions.

## Depends on

- [The back-door adjustment](../../probabilistic-graphical-models/causal-bayesian-networks/backdoor-adjustment.md)
- [d-separation](../../probabilistic-graphical-models/causal-bayesian-networks/dseparated.md)
- [Acyclic directed mixed graph](../latent-projection-and-c-components/admg.md)

## Proof depends on

- [The back-door adjustment](../../probabilistic-graphical-models/causal-bayesian-networks/backdoor-adjustment.md)
- [d-separation](../../probabilistic-graphical-models/causal-bayesian-networks/dseparated.md)

## Sources

- I. Shpitser, T. VanderWeele, J. M. Robins, *On the validity of covariate adjustment for estimating causal effects*, Proceedings of UAI 2010, 2010 (arXiv:1203.3515v1). Main theorem (Section 3). <https://arxiv.org/abs/1203.3515v1>
- E. Perkovic, J. Textor, M. Kalisch, M. H. Maathuis, *Complete graphical characterization and construction of adjustment sets in Markov equivalence classes of ancestral graphs*, Journal of Machine Learning Research 18(220):1-62, 2018. Section 4 (generalized adjustment criterion). [https://jmlr.org/papers/v18/16-319.html](https://jmlr.org/papers/v18/16-319.html)
