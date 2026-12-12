# Distortion map

A distortion map for a point $P$ of prime order $r$ and a non-degenerate bilinear pairing $e$ on $E[r]$ is an endomorphism $\psi$ of $E$ with $e(P,\psi(P))\ne1$.

Let $E$ be an elliptic curve over $\mathbb{F}_q$, let $r$ be a prime with $r\nmid q$ and $r\mid\#E(\mathbb{F}_q)$, let $E[r]$ be the $r$-torsion of $E$ over an algebraic closure $\overline{\mathbb{F}}_q$, a group isomorphic to $(\mathbb{Z}/r\mathbb{Z})^2$ by the [structure of prime-power torsion](../../../../../AlgebraicGeometry/elliptic-curves/isogenies-of-elliptic-curves/structure-of-prime-power-torsion.md), and let $e:E[r]\times E[r]\to\mu_r$ be a non-degenerate bilinear pairing. Let $P\in E(\mathbb{F}_q)$ have order exactly $r$. A *distortion map* with respect to $E$, $r$, $e$ and $P$ is an endomorphism $\psi$ of $E$, that is, an [isogeny](../../../../../AlgebraicGeometry/elliptic-curves/isogenies-of-elliptic-curves/isogeny-of-elliptic-curves.md) $E\to E$ over $\overline{\mathbb{F}}_q$, and hence a [group homomorphism](../../../../../GroupTheory/semigroups-and-monoids/group-homomorphism.md) of $E(\overline{\mathbb{F}}_q)$, such that

$$
e(P,\psi(P))\ne1 .
$$

## Depends on

- [Structure of the prime-power torsion of an elliptic curve](../../../../../AlgebraicGeometry/elliptic-curves/isogenies-of-elliptic-curves/structure-of-prime-power-torsion.md)
- [Isogeny of elliptic curves](../../../../../AlgebraicGeometry/elliptic-curves/isogenies-of-elliptic-curves/isogeny-of-elliptic-curves.md)
- [Group homomorphisms](../../../../../GroupTheory/semigroups-and-monoids/group-homomorphism.md)

## Sources

- S. D. Galbraith, *Mathematics of Public Key Cryptography*, Cambridge University Press, 2012, doi:10.1017/CBO9781139012843; numbering from the author's extended and corrected version 2.0 chapters, <https://www.math.auckland.ac.nz/~sgal018/crypto-book/crypto-book.html>, Definition 26.6.4.
