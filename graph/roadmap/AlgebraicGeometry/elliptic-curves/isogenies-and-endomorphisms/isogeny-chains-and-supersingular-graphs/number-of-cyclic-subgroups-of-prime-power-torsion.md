# Counting subgroups of prime-power order in the torsion of an elliptic curve

Let $E$ be an elliptic curve over a field $k$, let $\bar k$ be an algebraic closure of $k$, let $\ell$ be a prime different from $\operatorname{char}(k)$, and let $m\ge 1$ be an integer. Write $E[\ell^m](\bar k)$ for the subgroup of $E(\bar k)$ killed by multiplication by $\ell^m$. Every subgroup of $E(\bar k)$ of order $\ell^m$ lies in $E[\ell^m](\bar k)$. There are exactly

$$
1+\ell+\cdots+\ell^m=\frac{\ell^{m+1}-1}{\ell-1}
$$

such subgroups, of which exactly $\ell^m+\ell^{m-1}$ are cyclic.

Equivalently, there are $(\ell^{m+1}-1)/(\ell-1)$ classes of separable isogenies of degree $\ell^m$ from the base change $E_{\bar k}$ to elliptic curves over $\bar k$. Two such isogenies represent the same class exactly when one is obtained from the other by post-composing with an isomorphism of their target elliptic curves. Exactly $\ell^m+\ell^{m-1}$ of these classes have cyclic kernel.

## Depends on

- [Isogeny of elliptic curves](../isogenies-of-elliptic-curves/isogeny-of-elliptic-curves.md)
- [The degree of an isogeny](../isogenies-of-elliptic-curves/degree.md)
- [Cyclic isogeny](cyclic-isogeny.md)

## Proof depends on

- [Structure of the prime-power torsion of an elliptic curve](../isogenies-of-elliptic-curves/structure-of-prime-power-torsion.md)
- [Subgroups of order equal to the exponent in a rank-two prime-power group](subgroup-count-in-rank-two-prime-power-group.md)
- [Cyclic subgroups of maximal order in a rank-two prime-power group](cyclic-subgroup-count-in-rank-two-prime-power-group.md)
- [Every finite subgroup is the kernel of a separable isogeny](../isogenies-of-elliptic-curves/separable-isogeny-with-prescribed-kernel.md)
- [The kernel of a nonzero isogeny has order its separable degree](../isogenies-of-elliptic-curves/kernel-order-equals-separable-degree.md)

## Proof sketch

A finite group of order $\ell^m$ is killed by multiplication by $\ell^m$ when written additively. Since $\ell$ differs from the characteristic, $E[\ell^m](\bar k)$ is isomorphic to $(\mathbb{Z}/\ell^m\mathbb{Z})^2$, so the two group-theoretic counts apply. Every finite subgroup is the kernel of a separable quotient isogeny, unique up to post-composition with an isomorphism. Its degree equals its kernel order, so taking kernels gives the asserted correspondence and preserves cyclicity.

## Remarks

For $m=1$, both counts are $\ell+1$. The counts are geometric, not counts of isogenies defined over $k$ or counts of distinct isomorphism classes of targets: different kernels can give isomorphic targets.

## Sources

- Anamaria Costache, Brooke Feigon, Kristin Lauter, Maike Massierer, and Anna Puskás, *Ramanujan graphs in cryptography*, in *Research Directions in Number Theory* (2019), [arXiv:1806.05709v2](https://arxiv.org/pdf/1806.05709v2), Section 4, Lemma 4.6 (pp. 11–12), Corollary 4.8 (p. 12), and the discussion of isomorphic targets following Theorem 4.9 (p. 12).
