# A chain without backtracking composes to a cyclic isogeny

The composite of a chain of $m$ isogenies of prime degree $\ell$ without backtracking, with $\ell$ prime to the characteristic, is a cyclic isogeny of degree $\ell^m$.

Let $k$ be an algebraically closed field, $\ell$ a prime different from $\operatorname{char}k$, $m\ge1$, and let $\varphi_i\colon E_{i-1}\to E_i$, $1\le i\le m$, be a chain of $\ell$-isogenies [without backtracking](isogeny-chain-without-backtracking.md). Then $\varphi_m\circ\cdots\circ\varphi_1\colon E_0\to E_m$ is a [cyclic](cyclic-isogeny.md) isogeny of degree $\ell^m$.

## Depends on

- [Cyclic isogeny](cyclic-isogeny.md)
- [Chain of isogenies without backtracking](isogeny-chain-without-backtracking.md)

## Proof depends on

- [In positive characteristic, every nonzero isogeny is a separable isogeny after a power of Frobenius](../isogenies-of-elliptic-curves/frobenius-factorization-of-an-isogeny.md)
- [Degrees of isogenies multiply under composition](../isogenies-of-elliptic-curves/degree-is-multiplicative.md)
- [Existence and uniqueness of the dual isogeny](../isogenies-of-elliptic-curves/dual-isogeny.md)
- [Every finite subgroup is the kernel of a separable isogeny](../isogenies-of-elliptic-curves/separable-isogeny-with-prescribed-kernel.md)
- [A separable isogeny of prime degree is cyclic](prime-degree-separable-isogeny-is-cyclic.md)
- [Lifting a kernel generator through two non-backtracking steps](two-step-isogeny-kernel-generator-lift.md)
- [The kernel of a nonzero isogeny has order its separable degree](../isogenies-of-elliptic-curves/kernel-order-equals-separable-degree.md)
- [Finite subgroups of a cyclic group are determined by their orders](../../../../GroupTheory/group-basics/cyclic-groups/finite-subgroups-of-cyclic-group-determined-by-order.md)
- [Divisibility of points](../function-field-pullbacks-on-a-weierstrass-curve/exists-zsmul-eq-of-is-alg-closed.md)

## Sources

- Anamaria Costache, Brooke Feigon, Kristin Lauter, Maike Massierer, Anna Puskás, "Ramanujan graphs in cryptography", in *Research Directions in Number Theory (Women in Numbers IV)*, Association for Women in Mathematics Series 19, Springer (2019) 1–40, [doi:10.1007/978-3-030-19478-9_1](https://doi.org/10.1007/978-3-030-19478-9_1); numbers from arXiv:1806.05709v2, Lemma 4.4.
- Denis X. Charles, Eyal Z. Goren, Kristin E. Lauter, "Cryptographic Hash Functions from Expander Graphs", *Journal of Cryptology* 22 (2009) 93–113, [doi:10.1007/s00145-007-9002-x](https://doi.org/10.1007/s00145-007-9002-x), proof of Proposition 1.
