# Subgroups of order ℓ^m of an elliptic curve and separable ℓ^m-isogenies

For $\ell$ prime to the characteristic, an elliptic curve has $1+\ell+\cdots+\ell^m$ subgroups of order $\ell^m$, of which $\ell^m+\ell^{m-1}$ are cyclic. So it has that many separable, and cyclic, $\ell^m$-isogenies up to isomorphism of the target.

Let $E$ be an elliptic curve over a field $k$, $\ell$ a prime different from $\operatorname{char}k$, and $m\ge 1$. Every subgroup of $E(\bar k)$ of order $\ell^m$ lies in $E[\ell^m]$, and

$$
\#\{H\le E(\bar k):\#H=\ell^m\}=\frac{\ell^{m+1}-1}{\ell-1},\qquad \#\{H\le E(\bar k):H\cong\mathbb{Z}/\ell^m\mathbb{Z}\}=\ell^m+\ell^{m-1}.
$$

Equivalently, up to post-composition with an isomorphism of the target, $E$ has $(\ell^{m+1}-1)/(\ell-1)$ separable isogenies of degree $\ell^m$ defined over $\bar k$, of which $\ell^m+\ell^{m-1}$ are [cyclic](cyclic-isogeny.md); these are geometric counts, and over $k$ itself fewer subgroups may be defined. For $m=1$ both counts are $\ell+1$. The cyclic count is the value $\psi(\ell^m)=\ell^{m-1}(\ell+1)$ of the [Dedekind psi function](../../../NumberTheory/arithmetic-functions/divisor-totient-functions/part-01/dedekind-psi-function/dedekind-psi.md); on its own it is the result of [Cyclic subgroups of prime-power order](../nat-card-is-add-cyclic-add-subgroup-eq-d.md), stated there over an algebraically closed field.

## Proof sketch

Every subgroup of $E(\bar k)$ of order $\ell^m$ lies in $E[\ell^m]$, and $E[\ell^m]\cong(\mathbb{Z}/\ell^m\mathbb{Z})^2$, so both counts are the group-theoretic counts in $(\mathbb{Z}/\ell^m\mathbb{Z})^2$. The isogeny form follows because separable isogenies correspond to their kernels, up to post-composition with an isomorphism of the target.

## Depends on

- [Cyclic isogeny](cyclic-isogeny.md)
- [Structure of the prime-power torsion of an elliptic curve](../isogenies-of-elliptic-curves/structure-of-prime-power-torsion.md)
- [Dedekind psi function](../../../NumberTheory/arithmetic-functions/divisor-totient-functions/part-01/dedekind-psi-function/dedekind-psi.md)

## Proof depends on

- [Cyclic subgroups of prime-power order](../nat-card-is-add-cyclic-add-subgroup-eq-d.md), for the cyclic count
- [Subgroups of order ℓ^m of (ℤ/ℓ^m ℤ)²](subgroups-of-order-l-m-in-the-square-of-a-cyclic-group.md)
- [Dedekind psi function at prime powers](../../../NumberTheory/arithmetic-functions/divisor-totient-functions/part-01/dedekind-psi-function/dedekind-psi-prime-pow.md)
- [Every finite subgroup is the kernel of a separable isogeny](../isogenies-of-elliptic-curves/separable-isogeny-with-prescribed-kernel.md)
- [The kernel of a nonzero isogeny has order its separable degree](../isogenies-of-elliptic-curves/kernel-order-equals-separable-degree.md)

## Sources

- Anamaria Costache, Brooke Feigon, Kristin Lauter, Maike Massierer, Anna Puskás, "Ramanujan graphs in cryptography", in *Research Directions in Number Theory (Women in Numbers IV)*, Association for Women in Mathematics Series 19, Springer (2019) 1–40, [doi:10.1007/978-3-030-19478-9_1](https://doi.org/10.1007/978-3-030-19478-9_1); numbers from arXiv:1806.05709v2, Lemma 4.6 and Corollary 4.8.
- Steven D. Galbraith, *Mathematics of Public Key Cryptography*, Cambridge University Press (2012); extended and corrected version 2.0 of Chapter 25, [author's copy](https://www.math.auckland.ac.nz/~sgal018/crypto-book/ch25.pdf) (numbering of the extended version), Section 25.1, the paragraph before Exercise 25.1.1 ($\ell+1$ subgroups of order $\ell$).
- Denis X. Charles, Eyal Z. Goren, Kristin E. Lauter, "Cryptographic Hash Functions from Expander Graphs", *Journal of Cryptology* 22 (2009) 93–113, [doi:10.1007/s00145-007-9002-x](https://doi.org/10.1007/s00145-007-9002-x), Section 2.2.
