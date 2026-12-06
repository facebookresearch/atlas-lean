# The closed-monoidal Wirthmüller comparison data

Let $C$ and $D$ be closed symmetric monoidal categories with units $1_C$ and
$1_D$. Take adjunctions $L\dashv F\dashv R$ with $F:D\to C$ strong symmetric
monoidal. Require the canonical map $F\underline{\operatorname{Hom}}_D(Y,Z)\to
\underline{\operatorname{Hom}}_C(FY,FZ)$, adjunct to the image of evaluation,
to be an isomorphism. Choose $d\in C$ and an isomorphism $b:R1_C\cong Ld$.
Write $L^\# X=L(X\otimes d)$. The induction projection map
$\bar\pi_{Y,X}:L(FY\otimes X)\to Y\otimes LX$ is the $L\dashv F$ adjunct of
$FY\otimes X\xrightarrow{1\otimes\zeta_X}FY\otimes FLX\cong F(Y\otimes LX)$,
where $\zeta$ is the unit of $L\dashv F$. Require $\bar\pi$ to be an
isomorphism for every $Y,X$.

## Construction

By the closed comparison and adjunction,
$\underline{\operatorname{Hom}}_D(LX,1_D)\cong
R\underline{\operatorname{Hom}}_C(X,1_C)$. At $X=1_C$ this identifies $b$
with the corresponding duality isomorphism
$\underline{\operatorname{Hom}}_D(L1_C,1_D)\cong Ld$.

## Depends on

- [monoidal closed category](../../monoidal-closed-category.md)
- [adjunction](../../../adjunctions-and-kan-extensions/adjunction.md)

## Sources

- H. Fausk, P. Hu and J. P. May, *Isomorphisms between left and right adjoints*,
  Theory and Applications of Categories 11 (2003), 107–131, [published edition](https://tac.mta.ca/tac/volumes/11/4/11-04.pdf),
  §3, (3.1) and (3.3); Proposition 4.5 and the Wirthmüller context in §4; §6, (6.1)–(6.4), p. 120.
