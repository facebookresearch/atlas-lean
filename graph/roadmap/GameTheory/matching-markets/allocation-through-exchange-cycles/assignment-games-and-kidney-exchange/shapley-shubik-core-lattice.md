# Lattice structure of the assignment game core

The core of the assignment game is a complete lattice in which buyers and sellers have opposed interests, with a buyer-optimal point and a seller-optimal point.

**Setting.** An assignment game with buyers $B$, sellers $S$, surpluses $a_{ij}\ge0$ and core $\mathcal{C}\subseteq\mathbb{R}^B\times\mathbb{R}^S$. Order core points by $(u,v)\preceq(u',v')$ iff $u_i\le u'_i$ for all $i\in B$.

**Theorem (Shapley and Shubik 1971).** For $(u,v),(u',v')\in\mathcal{C}$, the points $(u\vee u',v\wedge v')$ and $(u\wedge u',v\vee v')$, with coordinatewise maximum $\vee$ and minimum $\wedge$, lie in $\mathcal{C}$. Hence $(\mathcal{C},\preceq)$ is a complete lattice, and there are unique points $(\bar u,\underline v)$ and $(\underline u,\bar v)$ in $\mathcal{C}$ with

$$
\underline u_i\le u_i\le\bar u_i\ (i\in B),\qquad\underline v_j\le v_j\le\bar v_j\ (j\in S)\quad\text{for all }(u,v)\in\mathcal{C}.
$$

The point $(\bar u,\underline v)$ is buyer optimal and seller pessimal, and $(\underline u,\bar v)$ the reverse: the order on buyers' payoffs reverses the order on sellers' payoffs.

## Depends on

- [Assignment game](assignment-game-model.md)

## Proof depends on

- [Assignment game core equals dual LP solutions](shapley-shubik-core-equals-dual-lp.md)

## Sources

- Lloyd S. Shapley and Martin Shubik, "The assignment game I: The core", *International Journal of Game Theory* 1(1):111–130, 1971, [doi:10.1007/bf01753437](https://doi.org/10.1007/bf01753437).
