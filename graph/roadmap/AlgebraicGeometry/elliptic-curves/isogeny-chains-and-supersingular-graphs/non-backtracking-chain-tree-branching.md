# Branching of the non-backtracking isogeny chain tree

Let $E_0$ be an elliptic curve over an algebraically closed field $k$, let $\ell$ be a prime different from $\operatorname{char}k$, and let $m\ge 1$ be an integer. Consider chains of degree-$\ell$ isogenies $\varphi_i:E_{i-1}\to E_i$ over $k$ starting at $E_0$, of lengths $0\le r\le m$. Take backtracking in the isomorphism-invariant sense: the chain has no backtracking if for every $1\le i<r$ there is no elliptic-curve isomorphism $v:E_{i-1}\to E_{i+1}$ over $k$ with $\varphi_{i+1}=v\circ\widehat{\varphi_i}$. Here $\widehat{\varphi_i}$ is the dual isogeny, whose two compositions with $\varphi_i$ are multiplication by $\ell$ on the respective curves. Use the non-backtracking chains as vertices modulo isomorphisms at successive curves: two chains of length $r$ with arrows $\varphi_i:E_{i-1}\to E_i$ and $\psi_i:F_{i-1}\to F_i$, where $F_0=E_0$, are equivalent if there are elliptic-curve isomorphisms $u_i:E_i\to F_i$ over $k$ for $0\le i\le r$ with $u_0=\operatorname{id}_{E_0}$ and $u_i\circ\varphi_i=\psi_i\circ u_{i-1}$ for $1\le i\le r$. Join each positive-length class to the class obtained by deleting its last arrow. This is a rooted tree of depth $m$: the empty chain is the root and has $\ell+1$ children, each vertex of length $1\le r<m$ has $\ell$ children, and the vertices of length $m$ are the leaves.

## Depends on

- [Chain of isogenies without backtracking](isogeny-chain-without-backtracking.md)

## Proof depends on

- [Kernels classify cyclic prime-power isogenies](cyclic-isogenies-classified-by-kernel.md)
- [The dual kernel detects backtracking](dual-kernel-detects-backtracking.md)
- [Counting subgroups of prime-power order in the torsion of an elliptic curve](number-of-cyclic-subgroups-of-prime-power-torsion.md)
- [The kernel of a nonzero isogeny has order its separable degree](../isogenies-of-elliptic-curves/kernel-order-equals-separable-degree.md)

## Sources

- Anamaria Costache, Brooke Feigon, Kristin Lauter, Maike Massierer, and Anna Puskás, "Ramanujan graphs in cryptography", Research Directions in Number Theory (Women in Numbers IV), Association for Women in Mathematics Series 19, Springer (2019), doi:10.1007/978-3-030-19478-9_1, arXiv:1806.05709v2, Section 4, p. 10 (the prime-degree kernel choices) and p. 12 (the paragraph immediately following Theorem 4.9).
