# Sequential posted-price mechanisms

In a combinatorial auction with $n$ buyers whose valuations $v_i$ over subsets of $M$ are monotone, satisfy $v_i(\emptyset) = 0$ and take values in $[0, 1]$, a *sequential posted-price mechanism* fixes item prices $p_j \ge 0$ and an arrival order $\pi$ of the buyers; each arriving buyer takes a set of the items not yet sold that maximizes $v_i(S) - \sum_{j \in S} p_j$. The *social welfare* of an allocation $X = (X_1, \dots, X_n)$ is $\mathrm{SW}(X) = \sum_i v_i(X_i)$.

## Depends on

None.

## Proof depends on

None.

## Sources

- Michal Feldman, Nick Gravin and Brendan Lucier, "Combinatorial Auctions via Posted Prices", Proceedings of the 26th Annual ACM-SIAM Symposium on Discrete Algorithms (SODA 2015), 123–135, doi:10.1137/1.9781611973730.10, Section 1, the model, and Section 3 (pp. 124–128).
