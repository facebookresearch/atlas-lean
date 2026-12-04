# Independent multi-item auctions and simple benchmarks

There are $n$ buyers and $m$ items, one copy each. Buyer $i$ has value $t_{ij}$ for item $j$, drawn independently across buyers and items from a finite-support distribution $D_{ij}$; buyers are either all *additive* (value for a set is the sum) or all *unit-demand* (value for a set is its maximum, and feasible allocations are matchings). The *reduced form* $\pi_{ij}(t_i)$ is the probability that buyer $i$ receives item $j$ when reporting $t_i$, over the mechanism and the others' types, and $p_i(t_i)$ the expected payment. $\mathrm{REV}$ denotes the optimal expected revenue over all Bayesian incentive compatible and Bayesian individually rational mechanisms. The benchmarks are:

- $\mathrm{SREV}$, for one buyer, the best revenue from posting a separate price on each item;
- $\mathrm{BREV}$, for one buyer, the best revenue from a single price on the grand bundle;
- $\mathrm{BVCG}$, the best revenue of the VCG mechanism with optimal entry fees $e_i(t_{-i})$;
- $\mathrm{OPT}^{\mathrm{COPIES}}$, the revenue of Myerson's optimal auction in the *copies setting*, where buyer $i$ is split into $m$ single-parameter copies, copy $(i, j)$ having value $t_{ij}$ for item $j$ only, under the same feasibility constraints.

## Depends on

None.

## Proof depends on

None.

## Sources

- Yang Cai, Nikhil R. Devanur and S. Matthew Weinberg, "A Duality Based Unified Approach to Bayesian Mechanism Design", Proceedings of the 48th Annual ACM Symposium on Theory of Computing (STOC 2016), 926–939, doi:10.1145/2897518.2897645, Section 2 (pp. 927–928).
