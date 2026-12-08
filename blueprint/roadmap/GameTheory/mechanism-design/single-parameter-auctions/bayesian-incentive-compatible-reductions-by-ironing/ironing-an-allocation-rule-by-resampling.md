# Ironing an allocation rule by resampling

For an algorithm $A$ in [Bayesian single-parameter algorithm design](bayesian-single-parameter-algorithm-design.md) and a profile $\mathcal I = (\mathcal I_1, \dots, \mathcal I_n)$ of sets of disjoint intervals, $\mathrm{Resample}(A, \mathcal I)$ replaces each $v_i$ lying in an interval $I \in \mathcal I_i$ by a fresh draw from $F_i$ restricted to $I$, and runs $A$ on the result. With $g_i(q) = x_i(F_i^{-1}(q))$ the allocation rule in quantile space and $G_i(q) = \int_0^q g_i(z)\,dz$, let $\bar G_i$ be the convex hull of $G_i$ and $\mathcal I_i$ the intervals of values on which $G_i(F_i(\cdot)) > \bar G_i(F_i(\cdot))$. The *ironed algorithm* is $\bar A = \mathrm{Resample}(A, \mathcal I)$.

## Depends on

- [Bayesian single-parameter algorithm design](bayesian-single-parameter-algorithm-design.md)

## Proof depends on

None.

## Sources

- Jason D. Hartline and Brendan Lucier, "Bayesian Algorithmic Mechanism Design", Proceedings of the 42nd ACM Symposium on Theory of Computing (STOC 2010), 301–310, doi:10.1145/1806689.1806732, Section 3.1–3.2, Definitions 3.1–3.3 (pp. 304–305).
