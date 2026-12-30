# The dual isogeny is pull-back of divisor classes

Identify the geometric points of an elliptic curve with its divisor classes of degree zero. Then the dual of a nonzero isogeny is the pull-back of divisor classes along it.

Let $k$ be a field with algebraic closure $\bar k$. For an elliptic curve $E$ over $k$ with origin $O$, write $(P)$ for the divisor given by a point $P\in E(\bar k)$, and $\operatorname{Pic}^0(E_{\bar k})$ for the group of divisors of degree $0$ on $E_{\bar k}$ modulo principal divisors. The map

$$
\alpha_E\colon E(\bar k)\to\operatorname{Pic}^0(E_{\bar k}),
$$

which sends $P$ to the class of $(P)-(O)$, is an isomorphism of groups.

Let $\varphi\colon E\to E'$ be a nonzero [isogeny](isogenies-of-elliptic-curves/isogeny-of-elliptic-curves.md) of elliptic curves over $k$. For $P\in E(\bar k)$, the ramification index $e_\varphi(P)\ge1$ is the order of vanishing at $P$ of $t\circ\varphi$, for a uniformizer $t$ of $E'_{\bar k}$ at $\varphi(P)$. The pull-back of divisors along $\varphi$ is the homomorphism $\varphi^*$ from divisors on $E'_{\bar k}$ to divisors on $E_{\bar k}$ with

$$
\varphi^*\bigl((Q)\bigr)=\sum_{P\in\varphi^{-1}(Q)}e_\varphi(P)\,(P)\qquad\text{for }Q\in E'(\bar k).
$$

It takes divisors of degree $0$ to divisors of degree $0$ and principal divisors to principal divisors. The homomorphism $\operatorname{Pic}^0(E'_{\bar k})\to\operatorname{Pic}^0(E_{\bar k})$ that it induces is again written $\varphi^*$.

The [dual isogeny](isogenies-of-elliptic-curves/dual-isogeny.md) $\hat\varphi\colon E'\to E$ is given on geometric points by

$$
\hat\varphi=\alpha_E^{-1}\circ\varphi^*\circ\alpha_{E'} .
$$

In other words, with $O'$ the origin of $E'$, the point $\hat\varphi(Q)$ is, for each $Q\in E'(\bar k)$, the only $R\in E(\bar k)$ such that $(R)-(O)$ is linearly equivalent to $\varphi^*\bigl((Q)-(O')\bigr)$.

## Depends on

- [Isogeny of elliptic curves](isogenies-of-elliptic-curves/isogeny-of-elliptic-curves.md)
- [Existence and uniqueness of the dual isogeny](isogenies-of-elliptic-curves/dual-isogeny.md)
- [Divisors on a curve](../../algebraic-curves/divisors-line-bundles-and-cohomology-of-curves/divisors-on-curves/divisors-on-a-curve/curve-divisor.md)
- [The principal polarization of an elliptic curve](../principal-polarization-of-an-elliptic-curve.md), its item 2, for the isomorphism $-\alpha_E$

## Proof depends on

- [Isogeny of elliptic curves](isogenies-of-elliptic-curves/isogeny-of-elliptic-curves.md), for a nonzero isogeny as a surjective homomorphism on geometric points
- [The principal polarization of an elliptic curve](../principal-polarization-of-an-elliptic-curve.md), its item 1, for elliptic curves as abelian varieties
- [Characterizations of isogenies of abelian varieties](../../abelian-varieties/rigidity-line-bundles-and-duality/isogenies-over-a-field/characterizations-of-isogenies.md), for a nonzero isogeny of elliptic curves as a finite flat morphism
- [Ramification indices times inertia degrees sum to the rank](../../../RingTheory/ramification/ramification-index-and-inertia-degree/sum-ramification-inertia-eq-finrank.md), for the number of points of a fibre of $\varphi$, counted with ramification indices

## Sources

- S. D. Galbraith, *Mathematics of Public Key Cryptography*, Cambridge University Press, 2012, doi:10.1017/CBO9781139012843; read as the author's extended and corrected version 2.0 of Chapters 7, 8 and 9, <https://www.math.auckland.ac.nz/~sgal018/crypto-book/crypto-book.html>, in its numbering and page numbers: Theorem 9.6.21 and its proof, pp. 176–177 (the formula for $\hat\varphi$, as the errata on that web page correct it for p. 151 of the printed book; for the details the proof refers to J. H. Silverman, *The Arithmetic of Elliptic Curves*, Theorem III.6.1 (not read; unverified)). The conventions are those of Definition 7.8.1, p. 138 (divisor classes), Theorems 7.9.8 and 7.9.9, pp. 142–143 (the isomorphism $\alpha_E$), Definition 8.2.8, p. 149 (ramification indices), and Definition 8.3.1, Theorem 8.3.8 and Corollary 8.3.10, pp. 150–152 (pull-back of divisors and of their classes).
