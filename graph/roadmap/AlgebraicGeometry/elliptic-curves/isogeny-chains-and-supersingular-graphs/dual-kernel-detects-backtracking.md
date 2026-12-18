# The dual kernel detects backtracking

Let $k$ be algebraically closed and let $\ell$ be a prime different from $\operatorname{char}k$. Fix a degree-$\ell$ isogeny $\varphi:E\to F$ of elliptic curves over $k$. Write $\widehat{\varphi}:F\to E$ for its dual, whose two compositions with $\varphi$ are multiplication by $\ell$ on the respective curves. For every degree-$\ell$ isogeny $\psi:F\to G$ over $k$, the two-step chain $(\varphi,\psi)$ backtracks, meaning that $\psi=u\circ\widehat{\varphi}$ for some elliptic-curve isomorphism $u:E\to G$ over $k$, if and only if $\ker(\psi)=\ker(\widehat{\varphi})$ as subgroups of $F(k)$.

## Depends on

- [Chain of isogenies without backtracking](isogeny-chain-without-backtracking.md)

## Proof depends on

- [Kernels classify cyclic prime-power isogenies](cyclic-isogenies-classified-by-kernel.md)
- [The kernel of a nonzero isogeny has order its separable degree](../isogenies-of-elliptic-curves/kernel-order-equals-separable-degree.md)

## Sources

- Anamaria Costache, Brooke Feigon, Kristin Lauter, Maike Massierer, and Anna Puskás, "Ramanujan graphs in cryptography", Research Directions in Number Theory (Women in Numbers IV), Association for Women in Mathematics Series 19, Springer (2019), doi:10.1007/978-3-030-19478-9_1, arXiv:1806.05709v2, Theorem 2.2, p. 5; Definition 4.1, p. 10; and proof of Lemma 4.4, p. 11 (comparison of the next kernel with the dual kernel).
