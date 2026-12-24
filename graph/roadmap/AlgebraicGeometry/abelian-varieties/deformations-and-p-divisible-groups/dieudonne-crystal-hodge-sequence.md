# The Hodge sequence in a Dieudonné crystal value

Fix a prime $p$ and a $p$-divisible group $X_0$ of constant height $h>0$ over a commutative
ring $R_0$. Consider surjections $R\twoheadrightarrow R_0$ of commutative rings with $p$ nilpotent
in $R$ and divided powers $\gamma$ on the kernel $I$. Require a bound $b$ such that
$\gamma_n(x)=0$ for every $x\in I$ and every $n\ge b$. Maps between these extensions are ring
maps over $R_0$ preserving the divided powers.

The covariant Dieudonné crystal assigns to such an extension a locally free $R$-module
$\mathbb D(X_0)_R$ of rank $h$. In crystal notation, a map $R\to R'$ of extensions gives an
isomorphism

$$
R'\otimes_R\mathbb D(X_0)_R\xrightarrow{\sim}\mathbb D(X_0)_{R'},
$$

compatible with identities and composition.

For each $p$-divisible group $X$ over $R$ with an identification of its reduction with $X_0$,
there is a functorial short exact sequence

$$
0\longrightarrow \operatorname{Lie}(X^t/R)^\vee
\longrightarrow \mathbb D(X_0)_R
\xrightarrow{q_X} \operatorname{Lie}(X/R)\longrightarrow 0.
$$

Here $X^t$ is the Serre dual and $M^\vee=\operatorname{Hom}_R(M,R)$ for an $R$-module $M$.
The tangent module $\operatorname{Lie}(X/R)$ at the identity is projective of rank $\dim(X/R)$.
The Hodge quotient is
$q_X$; its source is fixed by $X_0$ and the extension, while the quotient uses the lift $X$.

## Depends on

- [p-divisible group](p-divisible-group.md), including height and Serre duality
- [Divided-power operations on an ideal](../../../RingTheory/commutative-rings/ideals-and-ideal-operations/products-and-powers-of-ideals/divided-powers-on-ideals/operations-on-an-ideal.md)
- [A homomorphism compatible with divided powers](../../../RingTheory/commutative-rings/ideals-and-ideal-operations/products-and-powers-of-ideals/divided-powers-on-ideals/compatibility-of-a-homomorphism.md)
- [Tangent functor](../../group-schemes/p-divisible-groups/pdivisible-lie-models/tangent-functor.md),
  for the tangent modules of $X$ and $X^t$

## Proof depends on

- [Representability of the formal tangent functor of a p-divisible group](../../group-schemes/p-divisible-groups/formal-lie-model.md),
  for the finite projective cotangent module
- [The Cartier dual of a p-divisible group](../../group-schemes/p-divisible-groups/geometric-cartier-dual-tower.md),
  for the tower defining $X^t$

## Expansion

Separate the construction of the crystal value and its transition isomorphisms from the
identification of the kernel of $q_X$ with the cotangent module of the dual. The bound on the
individual operations above is the one in Chai and Oort (2.2).

## Sources

- C.-L. Chai and F. Oort, [*Moduli of abelian varieties and p-divisible groups: Density of Hecke
  orbits, and a conjecture by Grothendieck*](https://arxiv.org/pdf/math/0701479v1), Göttingen
  lecture notes, arXiv:math/0701479v1 (2007), (1.18) and (1.20), pp. 7–8, (2.2), p. 13, and
  Theorem (2.4)(i)–(ii), p. 14, restricted here to rings $R$ in which $p$ is nilpotent.
- T. Zink, [*Lectures on p-Divisible Group*](https://www.math.uni-bielefeld.de/~zink/pDivGr1.pdf),
  Bielefeld lecture notes, PDF of 22 September 2011, Definitions 2.45–2.46, p. 51, for maps of
  extensions and the base change convention for crystals.
