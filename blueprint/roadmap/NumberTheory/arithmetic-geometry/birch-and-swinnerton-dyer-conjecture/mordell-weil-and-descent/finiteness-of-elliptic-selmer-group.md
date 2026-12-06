# Finiteness of the n-Selmer group of an elliptic curve

For every elliptic curve $E$ over a number field $K$ and every positive integer $n \ge 1$, the $n$-Selmer group $\operatorname{Sel}^{(n)}(E/K)$ is finite.

Let $K$ be a number field, let $E$ be an elliptic curve over $K$, and let $n \ge 1$ be an integer. Then the $n$-Selmer group

$$
\operatorname{Sel}^{(n)}(E/K) = \ker\Bigl(H^1(G_K, E[n]) \longrightarrow \prod_v H^1(G_{K_v}, E(\bar{K}_v))\Bigr)
$$

is a finite abelian group annihilated by $n$.


This is the elliptic-curve case of item 3 of [Selmer groups of abelian varieties](../../cassels-tate-pairing/selmer-groups-of-abelian-varieties.md).

## Proof sketch

Choose a finite set $S$ of places of $K$ containing all archimedean places, all finite places of bad reduction for $E$, and all finite places dividing $n$. Every class in $\operatorname{Sel}^{(n)}(E/K)$ lies in the image of inflation from $H^1(G_{K, S}, E[n])$. Because $S$ and the discrete $G_{K, S}$-module $E[n] \cong (\mathbb{Z}/n\mathbb{Z})^2$ are both finite (with $|E[n]|$ supported on $S$), $H^1(G_{K, S}, E[n])$ is finite. Equivalently, after passing to the finite Galois extension $L = K(E[n])$ over which $G_L$ acts trivially on $E[n]$, the group $H^1(G_{L, S_L}, E[n])$ equals $\operatorname{Hom}_{\mathrm{cont}}(G_{L, S_L}, E[n])$ and is finite by the Hermite–Minkowski theorem (finitely many extensions of bounded degree unramified outside $S_L$) or by Kummer theory and finiteness of the $S_L$-Selmer group $L(S_L, n)$. Since $\operatorname{Sel}^{(n)}(E/K)$ embeds into $H^1(G_{K, S}, E[n])$, it is finite.

## Depends on

- [Selmer Group](../../../../AlgebraicGeometry/elliptic-curves/the-selmer-group-of-an-elliptic-curve/selmer-group.md), for the definition of $\operatorname{Sel}^{(n)}(E/K)$

## Proof depends on

- [Unramifiedness of the n-Selmer group outside bad places and n](unramified-selmer-inclusion.md), for the inclusion $\operatorname{Sel}^{(n)}(E/K) \subseteq H^1(G_{K, S}, E[n])$
- [Finiteness and cohomological dimension of Galois groups with restricted ramification](../../../algebraic-number-theory/galois-representations/galois-cohomology-of-number-fields/finiteness-and-cohomological-dimension-of-g-s.md), for finiteness of $H^1(G_{K, S}, E[n])$
- [Selmer Group](../../../../RingTheory/not-yet-classified/finite-selmer-group.md), for finiteness of the field $S$-Selmer group $L(S_L, n)$ in the Kummer descent route

## Sources

- Joseph H. Silverman, [*The Arithmetic of Elliptic Curves*](https://doi.org/10.1007/978-0-387-09494-6), 2nd ed., GTM 106, Springer, 2009, Chapter VIII, Proposition VIII.1.6, pp. 211–213, and Chapter X, Theorem X.4.2(b), pp. 332–333.
