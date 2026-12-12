# Non-backtracking expander-graph walk hash function

Given a $k$-regular expander graph $G = (V, E)$ with $k \ge 3$ and a fixed starting vertex $v_0 \in V$, the expander-graph walk hash function parses a message as base-$(k-1)$ digits specifying a non-backtracking walk in $G$ and outputs the terminal vertex.

Let $G = (V, E)$ be a $k$-regular graph ($k \ge 3$) equipped with a deterministic ordering of the $k$ incident edges at every vertex $v \in V$, and fix a starting vertex $v_0 \in V$ and an initial forbidden backtracking edge (or choose the first step among all $k$ neighbors).

The **non-backtracking expander-graph walk hash function** $H_{G, v_0} : \{0, \dots, k-2\}^\ell \to V$ takes a message $m = (d_1, \dots, d_\ell) \in \{0, \dots, k-2\}^\ell$ and iteratively moves from $v_{i-1}$ to $v_i$ along the $d_i$-th edge incident to $v_{i-1}$ distinct from the edge $\{v_{i-2}, v_{i-1}\}$ just traversed, outputting $H_{G, v_0}(m) = v_\ell$.

1. **Rapid mixing:** When $G$ is a Ramanujan graph (all nontrivial eigenvalues $|\lambda| \le 2\sqrt{k-1}$), a uniformly random non-backtracking walk of length $\ell = O(\log |V|)$ reaches a distribution exponentially close in total variation distance to the uniform distribution on $V$.
2. **Hardness reductions:** Finding a collision $H_{G, v_0}(m) = H_{G, v_0}(m')$ produces a nontrivial cycle (or two distinct non-backtracking walks between $v_0$ and $v_\ell$) in $G$, while finding a preimage of a target vertex $v^*$ solves the **path-finding problem** between $v_0$ and $v^*$ in $G$. The two canonical instantiations of Charles–Goren–Lauter are the LPS Ramanujan graphs $X^{p, q}$ and the Pizer supersingular $\ell$-isogeny graphs.

## Depends on

- [Lubotzky–Phillips–Sarnak (LPS) Ramanujan Cayley graphs](lubotzky-phillips-sarnak-ramanujan-graphs.md)
- [The Charles–Goren–Lauter walk with endpoint output](../../public-key/isogeny-and-lattice-foundations/supersingular-isogenies-and-quaternion-orders/cgl-endpoint-walk-hash.md)

## Proof depends on

None.

## Sources

- D. X. Charles, K. E. Lauter, and E. Z. Goren, "Cryptographic hash functions from expander graphs", *Journal of Cryptology* **22** (2009), 93–113, [doi:10.1007/s00145-007-9002-x](https://doi.org/10.1007/s00145-007-9002-x), Section 2.
