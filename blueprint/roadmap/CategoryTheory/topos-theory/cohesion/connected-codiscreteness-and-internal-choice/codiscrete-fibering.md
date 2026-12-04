# Codiscrete fiberings

Let $p:\mathcal E\to\mathcal S$ be a local geometric morphism of elementary toposes,
with $p^*\dashv p_*\dashv p^!$. Let $\alpha$ be the invertible unit of $p^*\dashv p_*$
and $\eta$ the unit of $p_*\dashv p^!$. The canonical map is
$\phi_B=p^!(\alpha_B)^{-1}\circ\eta_{p^*B}:p^*B\to p^!B$.

For $f:A\to B$ in $\mathcal S$, its **codiscrete fibering** is the pullback

$$
\Phi(f)=p^!A\times_{p^!B}p^*B,
\qquad f_0:\Phi(f)\to p^!A,\quad f_1:\Phi(f)\to p^*B,
$$

using $p^!f$ and $\phi_B$ as the two maps into $p^!B$.
A commuting square $(u,v):f\to f'$ induces the unique map $\Phi(f)\to\Phi(f')$ with
projections $p^!u\circ f_0$ and $p^*v\circ f_1$; this defines
$\Phi:\mathcal S^{\to}\to\mathcal E$.

For fixed $B$, $f\mapsto f_1$ is the fully faithful right adjoint $(p/B)^!$ of the
slice direct image. That direct image sends $x:X\to p^*B$ to
$\alpha_B^{-1}\circ p_*x:p_*X\to B$.
Neither the Nullstellensatz nor finite-product preservation by an additional $p_!$ is
required for this construction.

## Depends on

- [Local geometric morphism](../../geometric-morphisms/connectedness-properties-of-geometric-morphisms/local-geometric-morphism.md)
- [Unit and counit criteria for the canonical transformations](../../../adjunctions-and-kan-extensions/points-to-pieces-transformations/unit-and-counit-criteria.md)

## Proof depends on

## Sources

- F. W. Lawvere and M. Menni, *Internal choice holds in the discrete part of any cohesive
  topos satisfying stable connected codiscreteness*, Theory and Applications of Categories 30
  (2015), 909–932, Definition 5.3, Lemmas 5.1 and 5.4, and §8's construction of $\Phi$.
  [Paper](https://tac.mta.ca/tac/volumes/30/26/30-26.pdf).
