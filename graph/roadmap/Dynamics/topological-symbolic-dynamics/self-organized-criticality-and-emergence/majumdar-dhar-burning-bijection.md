# Majumdar–Dhar burning bijection with spanning trees

Fix a total order on the edges incident to each non-sink vertex of a finite connected graph $G = (V, E)$ with sink $s \in V$. Recording the burning layer and chip-indexed parent edge during Dhar's burning algorithm defines an explicit bijection between the recurrent sandpile configurations $\mathcal{R}(G, s)$ and the spanning trees of $G$ rooted at $s$.

## Statement

Let $G = (V, E)$ be a finite connected undirected simple graph with $|V| \ge 2$ and sink $s \in V$, and for each $v \in \tilde{V} = V \setminus \{s\}$ fix a total order $\prec_v$ on its incident edges. Given a recurrent configuration $c \in \mathcal{R}(G, s)$, run Dhar's burning algorithm $B_0 = \{s\} \subsetneq B_1 \subsetneq \cdots \subsetneq B_R = V$ (with $B_{-1} = \varnothing$), and assign to each $v \in \tilde{V}$ its unique burning time $t(v) \in \{1, \dots, R\}$ with $v \in B_{t(v)} \setminus B_{t(v) - 1}$.

Let $L_k = B_k \setminus B_{k-1}$ be the $k$-th burning layer, and set $n_{\mathrm{prev}}(v) = |N_G(v) \cap B_{t(v)-2}|$ and $n_{\mathrm{curr}}(v) = |N_G(v) \cap L_{t(v)-1}|$. Because $v$ burns at round $t(v)$ and not at round $t(v) - 1$, we have $n_{\mathrm{curr}}(v) \ge 1$ and

$$
\deg_G(v) - n_{\mathrm{prev}}(v) - n_{\mathrm{curr}}(v) \le c(v) < \deg_G(v) - n_{\mathrm{prev}}(v),
$$

so the offset

$$
m(v) = c(v) - \deg_G(v) + n_{\mathrm{prev}}(v) + n_{\mathrm{curr}}(v)
$$

lies in $\{0, 1, \dots, n_{\mathrm{curr}}(v) - 1\}$. Let $e(v)$ be the $(m(v) + 1)$-th edge (under $\prec_v$) connecting $v$ to $B_{t(v)-1} \setminus B_{t(v)-2}$, and let $T(c) = \{e(v) : v \in \tilde{V}\}$.

Then:

1. (**Bijection.**) The map $c \mapsto T(c)$ is a bijection from $\mathcal{R}(G, s)$ onto the set $\mathcal{T}(G)$ of spanning trees of $G$.
2. (**Depth preservation.**) For every $v \in \tilde{V}$, the burning time $t(v)$ equals the tree distance from $v$ to the root $s$ in $T(c)$.

## Proof idea

For any $c \in \mathcal{R}(G, s)$, every $v \in \tilde{V}$ picks a unique parent edge $e(v)$ to a vertex with strictly smaller burning time $t(v) - 1$, so $T(c)$ has $|V| - 1$ edges and no cycles (hence is a spanning tree) with $\operatorname{dist}_{T(c)}(v, s) = t(v)$. Conversely, given any spanning tree $T \in \mathcal{T}(G)$, define the layers $B_r = \{v \in V : \operatorname{dist}_T(v, s) \le r\}$; for each $v \in \tilde{V}$ at tree depth $t(v) \ge 1$, its unique tree edge to $B_{t(v)-1} \setminus B_{t(v)-2}$ has a unique rank $m(v) \in \{0, \dots, n_{\mathrm{curr}}(v) - 1\}$ under $\prec_v$, which uniquely determines

$$
c(v) = \deg_G(v) - n_{\mathrm{prev}}(v) - n_{\mathrm{curr}}(v) + m(v) \in \{0, \dots, \deg_G(v) - 1\}.
$$

Running Dhar's burning algorithm on this reconstructed $c$ reproduces the exact layers $B_r$ by induction on $r$, proving that $c \in \mathcal{R}(G, s)$ and that the two maps are mutual inverses.

## Depends on

- [Abelian sandpile model on a finite graph with sink](abelian-sandpile-model-on-a-finite-graph.md)
- [Abelian confluence and odometer invariance of sandpile stabilization](sandpile-abelian-confluence-and-odometer.md)
- [Recurrent sandpile configurations and critical group](recurrent-sandpile-configurations-and-critical-group.md)
- [Dhar's burning algorithm for recurrent sandpiles](dhar-burning-algorithm.md)
- [Spanning tree](../../../GraphTheory/algebraic-graph-theory/spanning-trees-electrical-networks-and-sandpiles/kirchhoff-s-matrix-tree-theorem/is-spanning-tree.md)

## Proof depends on

- [Dhar's burning algorithm for recurrent sandpiles](dhar-burning-algorithm.md)
- [Spanning tree](../../../GraphTheory/algebraic-graph-theory/spanning-trees-electrical-networks-and-sandpiles/kirchhoff-s-matrix-tree-theorem/is-spanning-tree.md)

## Sources

- S. N. Majumdar and D. Dhar, ["Equivalence between the Abelian sandpile model and the $q \to 0$ limit of the Potts model"](https://doi.org/10.1016/0378-4371(92)90447-X), *Physica A* 185 (1992), no. 1–4, 129–145, Section 3.
- R. Cori and Y. Le Borgne, ["The sand-pile model and Tutte polynomials"](https://doi.org/10.1016/S0196-8858(02)00524-9), *Advances in Applied Mathematics* 30 (2003), no. 1–2, 44–52, Theorem 1.
- C. J. Klivans, [*The Mathematics of Chip-Firing*](https://doi.org/10.1201/9781315206899), CRC Press, 2018, Chapter 3, Theorem 3.1.3 and Section 3.4.
