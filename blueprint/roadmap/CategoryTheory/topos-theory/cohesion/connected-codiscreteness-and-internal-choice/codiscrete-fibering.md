# Codiscrete fiberings

Let $p:\mathcal E\to\mathcal S$ be a local geometric morphism of elementary toposes,
with $p^*\dashv p_*\dashv p^!$, and let $\phi:p^*\to p^!$ be the canonical
left-to-right transformation.

For $f:A\to B$ in $\mathcal S$, its **codiscrete fibering** is the pullback

$$
\Phi(f)=p^!A\times_{p^!B}p^*B,
\qquad f_0:\Phi(f)\to p^!A,\quad f_1:\Phi(f)\to p^*B,
$$

of $p^!f$ and $\phi_B$. A commuting square $(u,v):f\to f'$ induces the unique map
$\Phi(f)\to\Phi(f')$ with projections $p^!u\circ f_0$ and $p^*v\circ f_1$.
This defines $\Phi:\mathcal S^{\to}\to\mathcal E$ without requiring an extra left
adjoint, the Nullstellensatz, finite-product preservation or Continuity.

## Depends on

- [Local geometric morphism](../../geometric-morphisms/connectedness-properties-of-geometric-morphisms/local-geometric-morphism.md)
- [Canonical transformation between fully faithful outer adjoints](../../../adjunctions-and-kan-extensions/points-to-pieces-transformations/left-to-right-transformation.md)

## Proof depends on

## Sources

- F. W. Lawvere and M. Menni, *Internal choice holds in the discrete part of any cohesive
  topos satisfying stable connected codiscreteness*, TAC 30 (2015), 909–932,
  Definition 5.3 and §8's construction of the functor $\Phi$.
  [Paper](https://tac.mta.ca/tac/volumes/30/26/30-26.pdf).
