# Shapley–Shubik: the core of the assignment game is a lattice with seller-optimal and buyer-optimal points

In the assignment game the core is the set of optimal dual solutions of the assignment linear program, and it is a lattice: taking the larger sellers' payoffs and the smaller buyers' payoffs of two core points, or the reverse, gives core points, so a seller-optimal and a buyer-optimal core point exist.

**Theorem (Shapley and Shubik, 1971).** Let $M$ (sellers) and $N$ (buyers) be finite disjoint sets and let $a_{ij} \ge 0$, for $i \in M$ and $j \in N$, be the surplus of the pair $\{i, j\}$. The *assignment game* is the transferable-utility game on $M \cup N$ with worth function $\nu$, where $\nu(S) = 0$ when $S \subseteq M$ or $S \subseteq N$, and in general $\nu(S)$ the maximum of $a_{i_1 j_1} + \dots + a_{i_k j_k}$ over all choices of distinct $i_1, \dots, i_k \in S \cap M$ and distinct $j_1, \dots, j_k \in S \cap N$, where $k = \min(|S \cap M|, |S \cap N|)$. A payoff vector $(u, v) \in \mathbb R^M \times \mathbb R^N$ is in the *core* if $\sum_{i \in S \cap M} u_i + \sum_{j \in S \cap N} v_j \ge \nu(S)$ for all $S$ and equality holds for $S = M \cup N$. By the source's Theorem 2, the core is exactly the set of optimal solutions of the dual of the assignment linear program, that is, of the vectors $(u, v) \ge 0$ with $u_i + v_j \ge a_{ij}$ for all $i, j$ minimizing $\sum_i u_i + \sum_j v_j$; it is nonempty, and the minimum equals $\nu(M \cup N)$. Moreover:

- (lattice lemma) if $(u', v')$ and $(u'', v'')$ are in the core, then so are $(\overline u, \underline v)$ and $(\underline u, \overline v)$, where $\overline u_i = \max(u'_i, u''_i)$, $\underline u_i = \min(u'_i, u''_i)$, $\overline v_j = \max(v'_j, v''_j)$ and $\underline v_j = \min(v'_j, v''_j)$;
- (extreme points) letting $u^{*}_i$ and $u_{*i}$ be the largest and smallest payoffs of seller $i$ over the core, and $v^{*}_j$ and $v_{*j}$ those of buyer $j$, the vectors $(u^{*}, v_{*})$ (seller-optimal) and $(u_{*}, v^{*})$ (buyer-optimal) are in the core, and no two core points are farther apart, in any norm that depends only on the absolute values of coordinate differences, than these two.

Thus the core is a lattice for the order in which $(u', v')$ precedes $(u'', v'')$ when $u' \le u''$ and $v' \ge v''$, with join $(\overline u, \underline v)$ and meet $(\underline u, \overline v)$.

## Expansion

The core and the dual solutions coincide because the assignment linear program has an integral optimum, so its value is $\nu(M \cup N)$, and the dual constraints are the core constraints of the two-player coalitions; constraints of larger coalitions follow by summing over the pairs of an optimal assignment for the coalition. For the lattice lemma, the pair inequalities hold for $(\underline u, \overline v)$ because $\underline u_i + \overline v_j \ge \min(u'_i + v'_j, u''_i + v''_j) \ge a_{ij}$, and similarly for $(\overline u, \underline v)$. Efficiency uses complementary slackness: label the pairs of an optimal assignment $(1,1), \dots, (k,k)$; every core point satisfies $u_i + v_i = a_{ii}$ for $i \le k$ and gives zero to every player outside the assignment, so $\underline u_i = a_{ii} - \overline v_i$ for $i \le k$, and the sums of the new vector add up to $\nu(M \cup N)$. The extreme points follow by applying the lemma repeatedly to finitely many core points attaining the extreme values.

Key unstated prerequisites needed before this node is ready for formalization:

- Integrality of the bipartite assignment polytope and linear programming duality with complementary slackness.
- The core of a transferable-utility game and its description by coalition inequalities.
- The fact that on every optimal dual solution, matched pairs of an optimal assignment exhaust their surplus and unmatched players receive zero.

## Depends on

- [Core allocation](is-core-allocation.md)
- [Bondareva–Shapley theorem](bondareva-shapley.md)

## Proof depends on

- [Core allocation](is-core-allocation.md)
- [Bondareva–Shapley theorem](bondareva-shapley.md)

## Sources

- Lloyd S. Shapley and Martin Shubik, "The assignment game I: the core", *International Journal of Game Theory* 1(1), 1971, 111–130, [https://doi.org/10.1007/BF01753437](https://doi.org/10.1007/BF01753437) (Section 2.2 for the characteristic function; Section 3.1, Theorem 2 for the core as the set of dual solutions; Theorem 3 and its lemma for the lattice structure and the seller-optimal and buyer-optimal points).
