# Karger–Klein–Tarjan theorem: randomized linear-time minimum spanning forest

A minimum spanning forest of an arbitrary weighted graph can be found in expected linear time using only edge-weight comparisons, combining Borůvka contractions with random edge sampling and linear-time MST verification.

**Theorem (Karger, Klein, and Tarjan, 1995).** Let $G = (V, E, w)$ be an undirected graph with $n$ vertices, $m$ edges, and real edge weights $w : E \to \mathbb{R}$ accessed only via pairwise comparisons. There exists a randomized Las Vegas algorithm that always outputs a minimum spanning forest of $G$ and runs in expected time $O(m + n)$ (and in time $O(m + n)$ with probability $1 - \exp(-\Omega(m))$).

## Depends on

- [Minimum spanning trees via graphs on the whole vertex set](is-minimum-spanning-tree-iff.md)

## Proof depends on

- [The blue rule: adding an MOE preserves extendability to an MST](blue-rule.md)
- [Component halving in Borůvka's algorithm](../boruvka-halving.md)

## Expansion

Add a planned proof-prerequisite page for the cycle property ($F$-heavy edges—edges strictly heavier than the maximum edge on their fundamental cycle in a forest $F$—belong to no minimum spanning forest of $G$). Prove: (1) the linear-time MST verification / $F$-heavy edge filtering subroutine of Dixon–Rauch–Tarjan / King ($O(m + n)$ time via lowest common ancestors and path maxima); (2) the Karger–Klein–Tarjan sampling lemma: if $G(p)$ keeps each edge independently with probability $p$ and $F$ is a minimum spanning forest of $G(p)$, then the expected number of $F$-light edges in $G$ is at most $n / p$; and (3) interleaving two Borůvka contraction phases ([Component halving in Borůvka's algorithm](../boruvka-halving.md), [The blue rule: adding an MOE preserves extendability to an MST](blue-rule.md), reducing vertices to $\le n/4$) with $p = 1/2$ sampling and recursive calls yields expected work $T(m, n) \le c(m + n) + T(m/2, n/4) + T(n/2, n/4) = O(m + n)$.

## Sources

- D. R. Karger, P. N. Klein, and R. E. Tarjan, "A randomized linear-time algorithm to find minimum spanning trees", *Journal of the ACM* 42(2) (1995), 321–328.
