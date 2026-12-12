# The reverse edge of a supersingular isogeny

Let $p$ and $\ell$ be distinct primes with $p\equiv1\pmod{12}$, and work over $k=\overline{\mathbb F}_p$. Let $E$ be a supersingular elliptic curve, let $H\subset E(k)$ be a subgroup of order $\ell$, and let $q:E\to E/H$ be the quotient isogeny. Fix a curve $E'$ isomorphic to $E/H$. For any isomorphism $u:E/H\to E'$ put $\varphi=u\circ q$. The subgroup

$$
B=\ker(\widehat\varphi)\subset E'(k)
$$

has order $\ell$ and is independent of $u$. In the supersingular $\ell$-isogeny graph it specifies the reverse of the edge with kernel $H$: its source is $j(E')$ and $E'/B$ is isomorphic to $E$.

## Proof sketch

Charles, Goren and Lauter explain the independence in Section 4: the only automorphisms of the supersingular target are $\pm1$, so changing $u$ can only change $\varphi$ to $-\varphi$. Their duals differ by the same sign and have the same kernel. The dual is a degree-$\ell$ isogeny back to $E$; since $\ell\ne p$, it is separable.

## Depends on

- [Supersingular isogeny graphs](supersingular-isogeny-graph.md)
- [Quotient isogeny with prescribed kernel](../../../../../AlgebraicGeometry/elliptic-curves/isogenies-of-elliptic-curves/separable-isogeny-with-prescribed-kernel.md)
- [Dual isogeny](../../../../../AlgebraicGeometry/elliptic-curves/isogenies-of-elliptic-curves/dual-isogeny.md)

## Proof depends on

- [Supersingularity is invariant under isogeny](../../../../../AlgebraicGeometry/elliptic-curves/isogenies-of-elliptic-curves/supersingularity-is-an-isogeny-invariant.md)
- [Supersingular automorphisms for primes congruent to one modulo twelve](../../../../../AlgebraicGeometry/elliptic-curves/supersingular-elliptic-curves/supersingular-automorphisms-when-p-is-one-mod-twelve.md)
- [Additivity of the dual isogeny](../../../../../AlgebraicGeometry/elliptic-curves/isogenies-of-elliptic-curves/properties-of-the-dual-isogeny.md)
- [Factorization into a power of Frobenius and a separable isogeny](../../../../../AlgebraicGeometry/elliptic-curves/isogenies-of-elliptic-curves/frobenius-factorization-of-an-isogeny.md)
- [The kernel has order equal to the separable degree](../../../../../AlgebraicGeometry/elliptic-curves/isogenies-of-elliptic-curves/kernel-order-equals-separable-degree.md)

## Sources

- Denis X. Charles, Eyal Z. Goren and Kristin E. Lauter, [“Cryptographic Hash Functions from Expander Graphs”](https://doi.org/10.1007/s00145-007-9002-x), *Journal of Cryptology* 22 (2009), 93–113, §2.2 and §4, p. 97, paragraph defining the edge set.
- Anamaria Costache, Brooke Feigon, Kristin Lauter, Maike Massierer and Anna Puskás, [“Ramanujan graphs in cryptography”](https://doi.org/10.1007/978-3-030-19478-9_1), in *Research Directions in Number Theory* (2019), 1–40; [arXiv:1806.05709v2](https://arxiv.org/abs/1806.05709v2), §2, Theorem 2.2, Lemma 2.3 and the definition of the supersingular isogeny graph.
