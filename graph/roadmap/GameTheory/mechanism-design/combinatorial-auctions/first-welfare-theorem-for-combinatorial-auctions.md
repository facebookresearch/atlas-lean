# First welfare theorem for combinatorial auctions

In a combinatorial auction with finitely many bidders and items and arbitrary real valuations $v_i$, let $(S, p)$ be a [Walrasian equilibrium](combinatorial-auction-lp-relaxation-and-walrasian-equilibrium.md). Then the allocation $S$ has social welfare $\sum_i v_i(S_i)$ at least that of every allocation $T$ of pairwise disjoint bundles. If moreover $v_i(\emptyset) \ge 0$ for all bidders, then $\sum_i v_i(S_i)$ is the greatest objective value of the LP relaxation over its feasible region, attained by the integral point of $S$.

## Sources

- Liad Blumrosen and Noam Nisan, "Combinatorial Auctions", Algorithmic Game Theory, Cambridge University Press, 2007, Theorem 11.13. The source states the fractional LP conclusion for normalized valuations ($v_i(\emptyset)=0$). The statement above allows arbitrary real values for the comparison with disjoint allocations and only requires $v_i(\emptyset)\ge0$ for the LP conclusion.
