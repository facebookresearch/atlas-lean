# Gale's feasibility condition for transportation problems

Let finitely many sources have supplies $a_i \ge 0$ and finitely many destinations have demands $d_j \ge 0$, with $\sum_i a_i = \sum_j d_j$. Let $E$ be the set of allowed source–destination pairs. A shipment $x$ is a nonnegative matrix that vanishes outside $E$ and has row sums $a_i$ and column sums $d_j$.

A shipment exists if and only if for every set $D$ of destinations,

$$
\sum_{j \in D} d_j \le \sum_{i \in N(D)} a_i,
$$

where $N(D)$ is the set of sources with an allowed pair into $D$. If these inequalities hold and supplies and demands are integral, there is an integral shipment. Under these same conditions, for every real cost matrix $(c_{ij})$ the minimum of $\sum_{i,j} c_{ij}x_{ij}$ over feasible shipments is attained at an integral shipment.

## Proof depends on

- [Hoffman's circulation theorem](hoffman-circulation-theorem.md) for the bounded flows on the bipartite network and the integral rounding between the floors and ceilings of the shipment entries.

## Sources

- D. Gale, *A theorem on flows in networks*, Pacific Journal of Mathematics 7 (1957), 1073–1082, §2, Feasibility Theorem and the integrality remark following its proof. The destination-set condition specializes Gale's cut condition. <https://msp.org/pjm/1957/7-2/pjm-v7-n2-p04-p.pdf>
- A. Schrijver, *A Course in Combinatorial Optimization*, CWI and University of Amsterdam, 2017, §4.5, Theorems 4.6–4.7 and Exercise 4.13 for bounded circulation and rounding. Corollary 8.1a (§8.2) and Theorem 8.4 (§8.4) give the total-unimodularity route to an integral minimum. <https://homepages.cwi.nl/~lex/files/dict.pdf>
