# Jain–Vazirani primal-dual facility location and k-median

Jain and Vazirani's primal-dual algorithm for metric facility location raises client duals until facilities are paid for, then opens an independent set of them. It is a 3-approximation that charges facility costs three times, and Lagrangian relaxation of the facility count turns it into a 6-approximation for $k$-median.

**Theorem (Jain and Vazirani, 2001).** An instance of the *metric uncapacitated facility location problem* (UFL) consists of finite disjoint sets $F$ of facilities and $C$ of clients with $F \ne \emptyset$ and $C \ne \emptyset$, rational opening costs $f_i \ge 0$ for $i \in F$, and rational connection costs $c_{ij} \ge 0$ for $i \in F$, $j \in C$ satisfying $c_{ij} \le c_{ij'} + c_{i'j'} + c_{i'j}$ for all $i, i' \in F$ and $j, j' \in C$ (as is the case when $c$ is the restriction of a metric on $F \cup C$). A solution is a nonempty set $S \subseteq F$ of open facilities; its facility cost is $F_S = \sum_{i \in S} f_i$, its connection cost is $C_S = \sum_{j \in C} \min_{i \in S} c_{ij}$, and $\mathrm{OPT}$ is the minimum of $F_S + C_S$. Write $n = |F| + |C|$ and $m = |F|\,|C| \ge 1$. Running times count arithmetic operations and comparisons on the input numbers. Let $\mathrm{OPT}_{\mathrm{LP}} \le \mathrm{OPT}$ be the optimum of the standard LP relaxation of UFL. There is a deterministic algorithm running in time $O(m \log m)$ (for $m \ge 2$) that outputs a solution $S$ with

$$
C_S + 3 F_S \le 3\,\mathrm{OPT}_{\mathrm{LP}},
$$

so in particular $F_S + C_S \le 3\,\mathrm{OPT}$. For the *metric $k$-median problem* on such $F$ and $C$, where opening costs are absent and one must choose $S \subseteq F$ with $1 \le |S| \le k$ minimizing $C_S$ (for a given integer $1 \le k \le |F|$), suppose the connection costs are nonnegative integers given in binary with at most $L$ bits each. There is a deterministic algorithm running in time $O(m \log m\,(L + \log n))$ that outputs a solution of cost at most $6$ times the optimum.

## Expansion

Phase 1 raises the dual variable $\alpha_j$ of every unconnected client uniformly; once $\alpha_j \ge c_{ij}$ client $j$ starts contributing $\alpha_j - c_{ij}$ towards facility $i$, a facility becomes temporarily open when the contributions reach $f_i$, and clients reaching a temporarily open facility stop growing. Phase 2 opens a maximal set of temporarily open facilities no two of which receive positive contribution from a common client. Directly connected clients pay their connection and facility cost exactly from $\alpha_j$; for the others the triangle inequality bounds the connection cost by $3\alpha_j$. Summing gives $C_S + 3F_S \le 3\sum_j \alpha_j$, and $\alpha$ is feasible for the dual LP, whose value is at most $\mathrm{OPT}_{\mathrm{LP}}$ by weak duality.

For $k$-median, a uniform facility cost $z$ is a Lagrange multiplier. A binary search on $z$ over the range determined by the $L$-bit costs (with the source's tie-breaking among the algorithm's events) either finds a value of $z$ at which the algorithm opens exactly $k$ facilities, in which case that solution is a $3$-approximation of $k$-median, or two values $z_1 < z_2$, close enough by the precision bound of the source, at which it opens $k_1 > k$ and $k_2 < k$ facilities. In the second case the Lagrangian-multiplier-preserving inequality $C_S + 3F_S \le 3\,\mathrm{OPT}_{\mathrm{LP}}$ for both solutions bounds the cost of their convex combination with exactly $k$ facilities in expectation, and the source's rounding of this bi-point solution to an integral set of exactly $k$ facilities loses a further factor $2$, giving $6$.

Key unstated prerequisites needed before this node is ready for formalization:

- Standard LP relaxation of UFL and its dual, with weak duality.
- Triangle-inequality bound $c_{ij} \le 3\alpha_j$ for clients connected through a conflicting facility.
- Lagrangian relaxation of $k$-median with a uniform facility cost, the binary search with its precision bound in terms of $L$, and the exact-$k$ case.
- Rounding a bi-point solution with $k_1 > k > k_2$ facilities to exactly $k$ facilities at a factor-$2$ loss.

## Depends on

- [Formulation and LP lower bound for uncapacitated facility location](../../../../TheoryOfComputation/np-completeness/set-systems-and-location/facility-location/facility-location-formulation-and-lp-bound.md)

## Proof depends on

- [Formulation and LP lower bound for uncapacitated facility location](../../../../TheoryOfComputation/np-completeness/set-systems-and-location/facility-location/facility-location-formulation-and-lp-bound.md)

## Sources

- K. Jain and V. V. Vazirani, "Approximation algorithms for metric facility location and k-median problems using the primal-dual schema and Lagrangian relaxation", Journal of the ACM 48(2) (2001), 274–296, [https://doi.org/10.1145/375827.375845](https://doi.org/10.1145/375827.375845) (main theorems for facility location ($C_S + 3F_S \le 3\,\mathrm{OPT}_{\mathrm{LP}}$, time $O(m\log m)$) and for $k$-median (factor $6$, time $O(m \log m (L + \log n))$), stated in Section 1 and proved in the facility-location and $k$-median sections).
