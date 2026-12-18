# Reversal of supersingular isogeny kernels when $p\equiv1\pmod{12}$

Let $p,\ell$ be distinct primes with $p\equiv1\pmod{12}$. Let $E,E'$ be supersingular elliptic curves over an algebraic closure $k$ of $\mathbb F_p$. Count subgroups, not isomorphisms of the target. Write

$$
S(E,E')=\{H\le E(k):\#H=\ell,\ E/H\cong_k E'\},
$$

where $E/H$ is the target of a separable isogeny with kernel $H$ and isomorphisms preserve the origin. For $H\in S(E,E')$, take any separable isogeny $\varphi:E\to E'$ over $k$ with kernel $H$ and write $\widehat\varphi$ for its dual.

The assignment $H\mapsto\ker\widehat\varphi$ gives a well-defined bijection from $S(E,E')$ to $S(E',E)$, with inverse given by the same rule in the other direction. In particular the two sets have equal cardinality, including when $E=E'$. These cardinalities count edges in opposite directions in the [supersingular isogeny graph](../../../ComputerScience/cryptography/public-key/isogeny-and-lattice-foundations/supersingular-isogenies-and-quaternion-orders/supersingular-isogeny-graph.md).

## Depends on

- [Supersingular elliptic curves](is-supersingular.md)
- [Supersingular isogeny graphs and their edge convention](../../../ComputerScience/cryptography/public-key/isogeny-and-lattice-foundations/supersingular-isogenies-and-quaternion-orders/supersingular-isogeny-graph.md)
- [Isogenies of elliptic curves](../isogenies-of-elliptic-curves/isogeny-of-elliptic-curves.md)
- [Separable isogenies with prescribed kernel and uniqueness of the quotient](../isogenies-of-elliptic-curves/separable-isogeny-with-prescribed-kernel.md)
- [Existence, uniqueness and degree of the dual isogeny](../isogenies-of-elliptic-curves/dual-isogeny.md)

## Proof depends on

- [Automorphisms of supersingular curves when $p\equiv1\pmod{12}$](automorphisms-of-supersingular-curves-mod-twelve.md)
- [Frobenius factorization and separability in degree prime to $p$](../isogenies-of-elliptic-curves/frobenius-factorization-of-an-isogeny.md)
- [Kernel order and separable degree](../isogenies-of-elliptic-curves/kernel-order-equals-separable-degree.md)
- [Uniqueness and degree of the dual isogeny](../isogenies-of-elliptic-curves/dual-isogeny.md), applied to $-\varphi$ and to $\widehat\varphi$.

## Sources

- D. X. Charles, E. Z. Goren and K. E. Lauter, [*Cryptographic Hash Functions from Expander Graphs*](https://www.math.mcgill.ca/goren/PAPERSpublic/CharlesGorenLauterHash.pdf), *Journal of Cryptology* **22** (2009), §4, p. 97, construction of the reverse edge by its kernel.
- A. Costache, B. Feigon, K. Lauter, M. Massierer and A. Puskás, [*Ramanujan graphs in cryptography*](https://arxiv.org/pdf/1806.05709v2), in *Research Directions in Number Theory (Women in Numbers IV)* (2019), §2, p. 5 of arXiv:1806.05709v2, for identification up to target automorphisms and reversal by duality.
