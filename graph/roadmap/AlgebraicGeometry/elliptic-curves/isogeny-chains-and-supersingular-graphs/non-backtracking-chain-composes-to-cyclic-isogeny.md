# A chain without backtracking composes to a cyclic isogeny

The composite of a chain of $m$ isogenies of prime degree $\ell$ without backtracking, with $\ell$ prime to the characteristic, is a cyclic isogeny of degree $\ell^m$.

Let $k$ be an algebraically closed field, $\ell$ a prime different from $\operatorname{char}k$, $m\ge1$, and let $\varphi_i\colon E_{i-1}\to E_i$, $1\le i\le m$, be a chain of $\ell$-isogenies [without backtracking](isogeny-chain-without-backtracking.md). Then $\varphi_m\circ\cdots\circ\varphi_1\colon E_0\to E_m$ is a [cyclic](cyclic-isogeny.md) isogeny of degree $\ell^m$.

## Depends on

- [Cyclic isogeny](cyclic-isogeny.md)
- [Chain of isogenies without backtracking](isogeny-chain-without-backtracking.md)

## Proof depends on


- [Degrees of isogenies multiply under composition](../isogenies-of-elliptic-curves/degree-is-multiplicative.md)
- [Existence and uniqueness of the dual isogeny](../isogenies-of-elliptic-curves/dual-isogeny.md)
- [Every finite subgroup is the kernel of a separable isogeny](../isogenies-of-elliptic-curves/separable-isogeny-with-prescribed-kernel.md)
- [A separable isogeny of prime degree is cyclic](prime-degree-separable-isogeny-is-cyclic.md)
- [Lifting a kernel generator through two non-backtracking steps](two-step-isogeny-kernel-generator-lift.md)
- [The kernel of a nonzero isogeny has order its separable degree](../isogenies-of-elliptic-curves/kernel-order-equals-separable-degree.md)

## Expansion

Multiplicativity gives degree $\ell^m$. Each factor is separable because its degree is prime to the characteristic, and separability is preserved by composition. Thus the kernel has order $\ell^m$. Prime-degree cyclicity handles $m=1$, and the two-step generator lift handles $m=2$.

For $m\ge3$, the suffix $\psi=\varphi_m\circ\cdots\circ\varphi_2$ still has no backtracking. Inductively its kernel is cyclic of order $\ell^{m-1}$. If $R_1$ generates this kernel, then $\ell^{m-2}R_1$ generates its unique order-$\ell$ subgroup, which is $\ker\varphi_2$. Use surjectivity of multiplication by $\ell$ on $E_1(k)$ to choose $Q$ with $\ell Q=R_1$, and set $R_0=\hat\varphi_1(Q)$. The dual identity gives $\varphi_1(R_0)=R_1$, so $R_0$ belongs to $\ker(\psi\circ\varphi_1)$. If $\ell^{m-1}R_0=\hat\varphi_1(\ell^{m-2}R_1)$ were zero, the order-$\ell$ kernels of $\hat\varphi_1$ and $\varphi_2$ would coincide. Separable isogenies with the same source and kernel differ by an isomorphism of their targets, so this equality would be backtracking. Hence $R_0$ has order $\ell^m$ and generates the full kernel.

The proof of Proposition 1 by Charles, Goren and Lauter takes the contrapositive route: the first prefix whose kernel is not cyclic ends at a backtracking step.

## Sources

- Anamaria Costache, Brooke Feigon, Kristin Lauter, Maike Massierer, Anna Puskás, "Ramanujan graphs in cryptography", in *Research Directions in Number Theory (Women in Numbers IV)*, Association for Women in Mathematics Series 19, Springer (2019) 1–40, [doi:10.1007/978-3-030-19478-9_1](https://doi.org/10.1007/978-3-030-19478-9_1); numbers from arXiv:1806.05709v2, Lemma 4.4.
- Denis X. Charles, Eyal Z. Goren, Kristin E. Lauter, "Cryptographic Hash Functions from Expander Graphs", *Journal of Cryptology* 22 (2009) 93–113, [doi:10.1007/s00145-007-9002-x](https://doi.org/10.1007/s00145-007-9002-x), proof of Proposition 1.
