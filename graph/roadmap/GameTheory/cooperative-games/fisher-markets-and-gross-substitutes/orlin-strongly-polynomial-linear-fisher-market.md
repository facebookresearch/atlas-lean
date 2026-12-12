# Orlin: a strongly polynomial algorithm for linear Fisher markets

Market clearing prices of a linear Fisher market with integral budgets and utilities can be computed in $O(n^4 \log n)$ time, where $n$ is the number of buyers plus goods, independently of the sizes of the numbers; this is the first strongly polynomial algorithm for the problem.

**Theorem (Orlin, 2010).** A *linear Fisher market* has a set $B$ of buyers and a set $G$ of divisible goods, each available in one unit; buyer $i$ has an integral budget $e_i > 0$ and an integral utility $U_{ij} \ge 0$ for all of good $j$, and its utility for fractions is linear. Assume every buyer has some good with $U_{ij} > 0$ and every good has some buyer with $U_{ij} > 0$ (otherwise that buyer or good is removed). For positive prices $p \in \mathbb R_{> 0}^{G}$ and spending $x_{ij} \ge 0$ (the money buyer $i$ spends on good $j$), let $\alpha_i(p) = \max_j U_{ij} / p_j$ be buyer $i$'s maximum bang-per-buck; a pair $(p, x)$ is an *equilibrium* if every buyer spends its whole budget ($\sum_j x_{ij} = e_i$), every good is exactly paid for ($\sum_i x_{ij} = p_j$), and $x_{ij} > 0$ only if $U_{ij} / p_j = \alpha_i(p)$. Restricting to positive prices loses nothing: under the assumptions above every good is wanted by some buyer with a positive budget, so at an equilibrium every good has a positive price, and the ratios $U_{ij}/p_j$ are defined. Let $n = |B| + |G|$, let $m$ be the number of pairs with $U_{ij} > 0$, and let $U_{\max}$ and $e_{\max}$ be the largest utility and budget; logarithms of these integers are read as $\log(1 + U_{\max})$ and $\log(1 + e_{\max})$, so that they are positive. Then an equilibrium can be computed in $O(n^4 \log(1 + U_{\max}) + n^3 \log(1 + e_{\max}))$ time by a weakly polynomial scaling algorithm, and in $O(n^4 \log n)$ time by a strongly polynomial algorithm; the running time can be improved further to $O((n^2 \log n)(m + n \log n))$. This improves the previous combinatorial bound $O(n^8 \log(1 + U_{\max}) + n^7 \log(1 + e_{\max}))$ of Devanur et al. The source also gives a faster algorithm for an approximate equilibrium, in a sense stricter than Garg and Kapoor's, with running time linear in $\log(1/\epsilon)$ for accuracy $0 < \epsilon < 1$; its exact approximation condition is not restated here and that result is not part of this statement.

## Expansion

The equilibrium conditions are Fisher's market equilibrium conditions and also the optimality conditions of the Eisenberg–Gale convex program. The algorithm maintains prices and a spending flow on the equality edges (pairs of maximum bang-per-buck) and works in scaling phases with a parameter $\Delta$; a phase turns a $\Delta$-feasible solution into a $\Delta/2$-feasible one by price increases and augmentations along equality edges, each phase running in $O(m + n \log n)$ time. The strongly polynomial version relies on *abundant* edges, which carry so much flow that they belong to the equality graph of every later solution: after a perturbation that keeps the equality graph acyclic and a fertility condition on prices, a new abundant edge appears within $O(\log n)$ scaling phases, so the number of scaling phases is $O(n \log n)$ in total, and the algorithm terminates once an optimal set of edges has been identified.

Key unstated prerequisites needed before this node is ready for formalization:

- The linear Fisher market model and the equivalence of its equilibrium conditions with optimality for the Eisenberg–Gale program, including uniqueness of equilibrium prices.
- The scaling framework with $\Delta$-feasible solutions and the procedure that raises prices and augments flow along equality edges.
- Abundant edges, the perturbation of utilities and the fertility analysis that bounds the number of phases independently of $U_{\max}$ and $e_{\max}$.
- The model of computation in which the running time is counted.

## Depends on

- [Eisenberg–Gale convex program for linear Fisher markets](../../../Economics/general-equilibrium/fisher-markets/eisenberggale-convex-program-for-linear-fisher-markets.md)

## Proof depends on

- [Eisenberg–Gale convex program for linear Fisher markets](../../../Economics/general-equilibrium/fisher-markets/eisenberggale-convex-program-for-linear-fisher-markets.md)

## Sources

- James B. Orlin, "Improved algorithms for computing Fisher's market clearing prices", *Proceedings of the 42nd ACM Symposium on Theory of Computing (STOC 2010)*, 2010, 291–300, [https://doi.org/10.1145/1806689.1806731](https://doi.org/10.1145/1806689.1806731) (main theorems).
- James B. Orlin, "Improved algorithms for computing Fisher's market clearing prices", in *Equilibrium Computation*, Dagstuhl Seminar Proceedings 10171, 2010, [https://drops.dagstuhl.de/opus/volltexte/2010/2672](https://drops.dagstuhl.de/opus/volltexte/2010/2672) (abstract and Section 1 for the model, the assumptions, the running times and the comparison with earlier algorithms; Section 3, Theorem 3.1 for the scaling algorithm and Theorem 3.2 for approximate solutions; Section 4 and Theorem 4.1 for the strongly polynomial algorithm).
