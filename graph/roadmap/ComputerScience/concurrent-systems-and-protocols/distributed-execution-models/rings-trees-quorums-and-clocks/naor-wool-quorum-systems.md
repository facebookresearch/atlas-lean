# Naor–Wool load bounds and the Paths quorum system

Every quorum system over n elements whose smallest quorum has c elements has load at least max(c/n, 1/c), hence at least 1/√n, and failure probability at least p^{nL}; the Paths quorum system, built from crossing paths in a grid, has load Θ(1/√n) and failure probability exponentially small in √n when elements fail with probability p < 1/2.

**Theorem (Naor and Wool, 1998).** Let $U$ be a finite nonempty universe with $|U| = n$, and let $\mathcal S = \{S_1, \dots, S_m\}$, $m \ge 1$, be a quorum system on $U$, that is, a nonempty family of nonempty subsets of $U$ any two of which (including a set with itself) intersect; this excludes the family $\{\emptyset\}$, for which $1/c$ would be undefined; let $c(\mathcal S) = \min_j |S_j|$. A *strategy* is a probability distribution $w = (w_1, \dots, w_m)$ on the quorums; it induces the load $\ell_w(i) = \sum_{j : i \in S_j} w_j$ on each element $i \in U$, and the *load* of $\mathcal S$ is

$$
L(\mathcal S) = \min_{w} \max_{i \in U} \ell_w(i).
$$

For $0 \le p \le 1$, let $F_p(\mathcal S)$ be the probability that every quorum contains a failed element when each element fails independently with probability $p$. Then:

1. $L(\mathcal S) \ge c(\mathcal S)/n$ and $L(\mathcal S) \ge 1/c(\mathcal S)$; consequently $L(\mathcal S) \ge 1/\sqrt{n}$;
2. $F_p(\mathcal S) \ge p^{\,n L(\mathcal S)}$ for every $p \in [0, 1]$;
3. for every $d \ge 1$, the Paths quorum system of order $d$, on $n = 2d^2 + 2d + 1$ elements, is defined as follows. $G(d)$ has vertices $\{0, \dots, d + 1\} \times \{0, \dots, d\}$ and all edges between horizontally or vertically adjacent vertices except the vertical edges on the boundary columns $0$ and $d + 1$; its planar dual $G^*(d)$ has one vertex per bounded face of $G(d)$ together with a top and a bottom outer vertex, and every edge $e$ of $G(d)$ crosses exactly one edge $e^*$ of $G^*(d)$. The elements of the universe are the pairs $\{e, e^*\}$, and a quorum is the set of elements on a left–right path in $G(d)$ (from column $0$ to column $d + 1$) together with the elements on a top–bottom path in $G^*(d)$. This system satisfies $(2d + 1)/(2d^2 + 2d + 1) \le L(\mathrm{Paths}) \le 2/(d + 1)$, so $L(\mathrm{Paths}) = \Theta(1/\sqrt{n})$;
4. there is a function $\varphi : (1/2, 1] \to (0, \infty)$ such that, with $q = 1 - p$, $F_p(\mathrm{Paths}) \le 2e^{-\varphi(q)d}$ for $p < 1/2$, $F_p(\mathrm{Paths}) \ge 1 - e^{-\varphi(p)d}$ for $p > 1/2$, and $1/2 < F_{1/2}(\mathrm{Paths}) \le 3/4$.

In the source's access model, in which every element is a server of unit capacity and each access uses one quorum chosen by the strategy, the capacity of $\mathcal S$, the highest normalized rate of quorum accesses it can serve, equals $1/L(\mathcal S)$; this is a normalized service rate under those assumptions, not a physical rate derivable from the set family alone.

## Expansion

Item 1 is linear-programming duality: $L(\mathcal S)$ is the value of a linear program whose dual assigns weights to elements; a uniform weight on all of $U$ certifies $L \ge c(\mathcal S)/n$ because every quorum receives weight at least $c(\mathcal S)/n$, and a uniform weight on a smallest quorum certifies $L \ge 1/c(\mathcal S)$ because, by the intersection property, every quorum meets it. Item 2 follows because the system fails whenever a smallest quorum fails entirely, and $c(\mathcal S) \le nL(\mathcal S)$ by item 1. For item 3, the lower bound applies item 1 to a smallest quorum of size $2d + 1$, and the upper bound uses the uniform strategy on the $d + 1$ quorums made of a straight horizontal path and a straight vertical dual path, which uses each element at most twice.

Item 4 is bond percolation: a live quorum exists exactly when there is an open left–right path in the grid and an open top–bottom path in the dual grid; by planar duality, the absence of an open left–right path is the existence of a closed top–bottom dual path, and exponential decay of crossing probabilities in subcritical percolation bounds both. The source further shows that for $p < 1/2$ the load stays $O(1/\sqrt{n})$ with probability exponentially close to $1$ even with failures.

Key unstated prerequisites needed before this node is ready for formalization:

- Linear programming duality, and the formulation of the load as a linear program with the fractional matching number as its dual quantity.
- Independent failures and the failure probability $F_p$ of a set system.
- Planar duality between left–right paths in a grid and top–bottom paths in its dual grid.
- Exponential decay of crossing probabilities in subcritical bond percolation on the square lattice, and the FKG inequality for the case $p = 1/2$.
- The general fact, cited by the source, that $F_p(\mathcal S) \ge 1/2$ for $p \ge 1/2$ and that it exceeds $1/2$ at $p = 1/2$ for dominated systems.

## Depends on

- [Quorum system](../../paxos-consensus/quorum-system.md)

## Proof depends on

- [Quorum system](../../paxos-consensus/quorum-system.md)

## Sources

- Moni Naor and Avishai Wool, "The Load, Capacity, and Availability of Quorum Systems", *SIAM Journal on Computing* 27(2), 1998, 423–447, [https://doi.org/10.1137/s0097539795281232](https://doi.org/10.1137/s0097539795281232) (definitions of load, capacity and failure probability; the load lower bounds and the load–availability trade-off; the Paths system, its load and its failure probability via percolation).
