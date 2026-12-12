# Irving–Leather–Gusfield: egalitarian stable marriage via rotations

For stable marriage with complete strict preferences, a stable matching minimizing the total rank of partners over all men and women can be computed in polynomial time, by computing the rotations and a sparse precedence graph and then solving a minimum-weight closure problem as a minimum cut.

**Theorem (Irving, Leather and Gusfield, 1987; Gusfield, 1987).** Consider $n$ men and $n$ women, each with a strict ranking of all members of the opposite sex, and write $r_x(y)\in\{1,\dots,n\}$ for the position of $y$ in $x$'s list. For a stable matching $\mu$ let $c(\mu)=\sum_m r_m(\mu(m))+\sum_w r_w(\mu(w))$, the total of the positions of partners. In the unit-cost model of arithmetic on integers of $O(\log n)$ bits, a stable matching minimizing $c$ (equivalently, maximizing the average satisfaction when satisfaction is measured by partner position) can be computed in $O(n^4)$ time. The computation has three separate outputs. First, all rotations of the instance, of total size $O(n^2)$, are found in $O(n^2)$ time. Second, a directed acyclic graph $G$ on the rotations with $O(n^2)$ edges is built in $O(n^2)$ time, whose transitive closure is the precedence order of rotations; the transitive closure itself, which may have order $n^4$ pairs, is never listed. Third, a closed set of rotations of minimum total weight is computed, and eliminating its rotations from the man-optimal stable matching yields an optimal stable matching.

## Expansion

Stable matchings correspond bijectively to closed sets of the rotation precedence order, the set for $\mu$ being the rotations eliminated on the way from the man-optimal matching $M_0$ to $\mu$. Eliminating a rotation always changes the partner positions of the same people by the same amounts, so with $w(\rho)$ the change in $c$ caused by eliminating $\rho$ one has $c(\mu)=c(M_0)+\sum_{\rho}w(\rho)$, the sum over the closed set of $\mu$. The weights are integers of absolute value $O(n^2)$. A closed set is closed under predecessors in $G$ exactly when it is closed in the transitive closure. A minimum-weight closed set is found by Picard's reduction of the maximum-weight closure problem to a minimum $s$–$t$ cut: join the source to rotations of negative weight and rotations of positive weight to the sink with capacities $|w(\rho)|$, and add an arc of infinite capacity from each rotation to each of its immediate predecessors in $G$. The source side of a minimum cut is an optimal closed set, by the max-flow min-cut theorem. Gusfield's algorithms supply the rotations in $O(n^2)$ time and the sparse graph $G$ with outdegree at most $n$ per vertex; the original algorithm of Irving, Leather and Gusfield attains $O(n^4)$ overall.

Key unstated prerequisites needed before this node is ready for formalization:

- rotations of a stable marriage instance and the bijection between stable matchings and closed sets of rotations
- the sparse rotation graph whose transitive closure is the rotation precedence order
- Picard's reduction of maximum-weight closure to minimum cut, and the max-flow min-cut theorem
- the machine model: unit-cost arithmetic on integers of $O(\log n)$ bits

## Depends on

- [Stable matchings of a marriage market](stable-matching.md)
- [Stable Matching distributive](stable-matching-distributive.md)

## Proof depends on

- [Stable matchings of a marriage market](stable-matching.md)
- [Stable Matching distributive](stable-matching-distributive.md)
- [Max-flow min-cut theorem](../../../GraphTheory/matchings-and-flows/max-flow-min-cut-theorem/max-flow-min-cut.md)

## Sources

- Robert W. Irving, Paul Leather and Dan Gusfield, "An efficient algorithm for the “optimal” stable marriage", Journal of the ACM 34(3), 1987, pp. 532–543, [https://doi.org/10.1145/28869.28871](https://doi.org/10.1145/28869.28871) (main theorem, stated in the abstract).
- Dan Gusfield, "Three fast algorithms for four problems in stable marriage", SIAM Journal on Computing 16(1), 1987, pp. 111–128, [https://doi.org/10.1137/0216010](https://doi.org/10.1137/0216010) (Theorem 5 for finding all rotations, Theorem 7 for the closed-set correspondence, Lemmas 5 and 6 for the sparse rotation graph).
