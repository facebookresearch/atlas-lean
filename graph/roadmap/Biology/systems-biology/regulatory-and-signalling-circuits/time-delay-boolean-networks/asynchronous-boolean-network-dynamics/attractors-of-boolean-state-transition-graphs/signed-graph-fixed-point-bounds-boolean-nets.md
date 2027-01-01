# Sharp fixed-point bounds for Boolean networks from signed interaction graphs

Open problem posed by Aracena, Richard and Salinas: characterize the realizable signed digraphs for which Aracena's bound holds with equality, that is, for which some Boolean network with that signed interaction graph has exactly 2 to the power tau-plus fixed points, tau-plus being the minimum size of a vertex set meeting every non-negative cycle.

A Boolean network on $n \ge 1$ components is a map $f : \{0,1\}^n \to \{0,1\}^n$. Its interaction graph $G$ has an arc $uv$ when $f_v$ depends on $x_u$ (loops allowed). Following the source, the arc $uv$ gets the sign $\sigma(uv) = 1$ if $f_v(x) \le f_v(x + e_u)$ for all $x$ with $x_u = 0$, $\sigma(uv) = -1$ if $f_v(x) \ge f_v(x + e_u)$ for all such $x$, and $\sigma(uv) = 0$ otherwise, where $e_u$ is the $u$-th unit vector; the pair $(G, \sigma)$ is the signed interaction graph of $f$. The sign of a cycle is the product of the signs of its arcs, so a cycle is non-negative when this product is $0$ or $1$.

Call a signed digraph realizable if it is isomorphic to the signed interaction graph of some Boolean network; not every signed digraph is (for example, an arc of sign $0$ into a vertex of in-degree one cannot occur, since a Boolean function of one variable is monotone or constant). For a realizable signed digraph $(G, \sigma)$ let $\varphi(G, \sigma)$ be the maximum number of fixed points of a Boolean network whose signed interaction graph is isomorphic to $(G, \sigma)$, a maximum over a finite nonempty set, and let $\tau^+(G, \sigma)$ be the minimum size of a set of vertices intersecting every non-negative cycle. Aracena's theorem, as recorded in the source, is

$$\varphi(G, \sigma) \le 2^{\tau^+(G, \sigma)} .$$

The source states that the optimality of this bound is a difficult problem and suggests improving it with information on negative cycles. The problem asks for which realizable signed digraphs equality holds.

## What would settle it

A necessary and sufficient condition on a realizable signed digraph $(G, \sigma)$, stated through cycle parameters of the signed digraph, for $\varphi(G, \sigma) = 2^{\tau^+(G, \sigma)}$, with proof; for strongly connected signed digraphs whose cycles are all positive it must agree with the monotone characterization recorded below.

## Status

Status (as of 2026-12-12): Open problem as posed by Aracena, Richard and Salinas (2017, Section 1.1.3; further directions in Section 5). This page records the cited open problem and asserts no theorem or independent status certification beyond the cited sources.

Aracena proved the bound $2^{\tau^+}$. For monotone networks, where all arcs are positive, Aracena, Richard and Salinas bound the maximum number $\varphi_m(G)$ of fixed points using the minimum feedback vertex set size $\tau$, the maximum number $\nu$ of vertex-disjoint cycles and a refined packing number $\nu^*$, and prove that $\varphi_m(G) = 2^{\tau}$ if and only if $\nu^* = \tau$; they note that a strongly connected signed digraph with only positive cycles has $\varphi(G, \sigma) = \varphi_m(G)$. For every signed digraph they also prove the bound (18): $\varphi(G, \sigma)$ is at most the sum of the $\nu^+ + 1$ largest binomial coefficients $\binom{\tau^*_m}{k}$, where $\nu^+$ is the maximum number of vertex-disjoint non-negative cycles and $\tau^*_m$ is the minimum size of a monotone feedback vertex set of a signed digraph equivalent to $(G, \sigma)$ under switching of signs across a vertex set. In Section 5 they list further directions, including lower bounds for $\varphi(G, \sigma)$ and an improvement of (18).

## Depends on

None.

## Proof depends on

None.

## Expansion

A formal statement defines Boolean networks on `Fin n → Bool`, the arc signs in `{1, -1, 0}` as above, signed interaction graphs up to isomorphism, non-negative cycles, `τ⁺`, the predicate `Realizable (G, σ)`, and `φ (G, σ)` as a maximum over the finite nonempty set of realizing networks. The open problem asks for an explicit criterion `E (G, σ)` in terms of cycle parameters of the signed digraph (a decidable predicate alone is no answer, since `φ` can be computed by listing all networks) with `Realizable (G, σ) → (φ (G, σ) = 2 ^ τ⁺ (G, σ) ↔ E (G, σ))`.

## Sources

- J. Aracena, A. Richard and L. Salinas, *Number of fixed points and disjoint cycles in monotone Boolean networks*, SIAM Journal on Discrete Mathematics 31 (2017), 1702–1725, <https://doi.org/10.1137/16m1060868>; locators (Section 1.1.3, bound (18), Section 5) follow arXiv:1602.03109v2 <https://arxiv.org/abs/1602.03109v2>.
- J. Aracena, *Maximum number of fixed points in regulatory Boolean networks*, Bulletin of Mathematical Biology 70 (2008), 1398–1409. <https://doi.org/10.1007/s11538-008-9304-7>
