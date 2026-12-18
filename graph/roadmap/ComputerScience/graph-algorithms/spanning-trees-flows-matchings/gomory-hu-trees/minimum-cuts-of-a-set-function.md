# Minimum s-t cut of a set function

Let $V$ be a finite set and let $f$ assign to each subset of $V$ a value in a linearly ordered abelian group $\beta$. For vertices $s, t \in V$, a subset $X \subseteq V$ is a **minimum $s$-$t$ cut** of $f$ when $X$ is an [$s$-$t$ cut](../../../../GraphTheory/matchings-and-flows/max-flow-min-cut-theorem/is-stcut.md), that is $s \in X$ and $t \notin X$, and $f(X) \le f(Y)$ for every subset $Y \subseteq V$ with $s \in Y$ and $t \notin Y$. When $s = t$ no subset is an $s$-$t$ cut, so no subset is a minimum $s$-$t$ cut. Several subsets may be minimum $s$-$t$ cuts at once, and $f$ need be neither symmetric nor submodular.

The common value $\lambda_f(s, t)$ of the minimum $s$-$t$ cuts is on [Value of a minimizing cut](min-stcut-value-eq.md), their existence for $s \ne t$ on [Existence of a minimum s-t cut](exists-is-minimum-stcut.md), and the motivating example, the cut capacities of an undirected graph with nonnegative weights, on [Undirected graph cut capacities are symmetric and submodular](cut-capacity-symmetric-submodular.md).

## Sources

- R. E. Gomory and T. C. Hu, "Multi-Terminal Network Flows", Journal of the Society for Industrial and Applied Mathematics 9(4), 1961.
- A. Schrijver, "Combinatorial Optimization: Polyhedra and Efficiency", Springer, 2003.
