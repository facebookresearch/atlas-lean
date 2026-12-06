# Unramifiedness of the n-Selmer group outside bad places and n

For an elliptic curve $E$ over a number field $K$ and an integer $n \ge 1$, every class in the $n$-Selmer group $\operatorname{Sel}^{(n)}(E/K)$ is unramified outside the finite set of places dividing $\infty$, $n$, or the bad reduction primes of $E$.

Let $K$ be a number field, let $E$ be an elliptic curve over $K$, and let $n \ge 1$ be a positive integer. Let $S$ be a finite set of places of $K$ containing all archimedean places, all finite places at which $E$ has bad reduction, and all finite places dividing $n$. Let $G_{K, S}$ denote the Galois group of the maximal algebraic extension of $K$ unramified outside $S$, and let $H^1(G_K, E[n]; S)$ be the subgroup of classes in $H^1(G_K, E[n])$ whose restriction to the inertia group $I_v \subseteq G_{K_v}$ is trivial for every place $v \notin S$. Then

$$
\operatorname{Sel}^{(n)}(E/K) \subseteq H^1(G_K, E[n]; S).
$$


This is the elliptic-curve case of item 4 of [Selmer groups of abelian varieties](../../cassels-tate-pairing/selmer-groups-of-abelian-varieties.md).

## Proof sketch

Let $\xi \in \operatorname{Sel}^{(n)}(E/K)$ and let $v \notin S$. By definition of the Selmer group, the restriction of $\xi$ to $H^1(G_{K_v}, E[n])$ lies in the image of the local Kummer map $E(K_v)/nE(K_v) \to H^1(G_{K_v}, E[n])$, so $\xi|_{G_{K_v}}$ is represented by the cocycle $\sigma \mapsto \sigma(Q) - Q$ for some $Q \in E(\bar{K}_v)$ with $nQ = P \in E(K_v)$. Because $v \notin S$, $E$ has good reduction at $v$ and $v \nmid n$. For every $\sigma \in I_v$, the point $\sigma(Q) - Q$ lies in $E[n]$ and reduces to $O$ modulo $v$ because inertia acts trivially on the residue field; by injectivity of reduction on prime-to-$v$ torsion, $\sigma(Q) = Q$. Thus $\xi|_{I_v} = 0$, and inflation-restriction identifies $H^1(G_K, E[n]; S)$ with the image of $H^1(G_{K, S}, E[n])$.

## Depends on

- [Selmer Group](../../../../AlgebraicGeometry/elliptic-curves/the-selmer-group-of-an-elliptic-curve/selmer-group.md), for the $n$-Selmer group $\operatorname{Sel}^{(n)}(E/K)$
- [Galois groups with restricted ramification and their modules](../../../algebraic-number-theory/galois-representations/galois-cohomology-of-number-fields/galois-groups-with-restricted-ramification.md), for the restricted-ramification Galois group $G_{K, S}$

## Proof depends on

- [Selmer Group](../../../../AlgebraicGeometry/elliptic-curves/the-selmer-group-of-an-elliptic-curve/selmer-group.md), for the local Kummer condition defining $\operatorname{Sel}^{(n)}(E/K)$
- [Néron–Ogg–Shafarevich criterion, easy direction](../../../../AlgebraicGeometry/elliptic-curves/good-reduction-torsion-unramified.md), for unramifiedness of $E[n]$ and injectivity of reduction on $n$-torsion outside $S$
- [Galois groups with restricted ramification and their modules](../../../algebraic-number-theory/galois-representations/galois-cohomology-of-number-fields/galois-groups-with-restricted-ramification.md), for the inflation identification of unramified-outside-$S$ cohomology

## Sources

- Joseph H. Silverman, [*The Arithmetic of Elliptic Curves*](https://doi.org/10.1007/978-0-387-09494-6), 2nd ed., GTM 106, Springer, 2009, Chapter X, Lemma X.4.3 (p. 333) for $H^1(G_K, E[n]; S)$ and Corollary X.4.4 (p. 334).
