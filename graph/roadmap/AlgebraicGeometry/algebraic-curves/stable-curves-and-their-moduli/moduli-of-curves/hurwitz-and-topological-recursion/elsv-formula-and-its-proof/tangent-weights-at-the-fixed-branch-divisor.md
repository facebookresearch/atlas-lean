# Tangent weights at the fixed branch divisor

Let $T=\mathbb C^*$ act by $[X:Y]\mapsto [a^{-1}X:Y]$ for $a\in T$, so the tangent weight at $\infty=[1:0]$ is $1$. For integers $k,r\ge0$ set $b=k+r$ and

$$
B=\operatorname{Sym}^b\mathbb P^1,\quad
L_\infty=k\cdot\infty+\operatorname{Sym}^r\mathbb P^1,\quad
p=k\cdot\infty+r\cdot 0,
$$

where $0=[0:1]$. Write $t$ for the equivariant first Chern class of the weight-one character. The weights on $T_p L_\infty$ are $-1,\ldots,-r$ and those on the normal space of $L_\infty$ in $B$ at $p$ are $1,\ldots,k$, all with multiplicity one.

In equivariant Chow theory the point class on $L_\infty$ and the class of $L_\infty$ on $B$ therefore restrict to

$$
[p]_{L_\infty}|_p=(-1)^r r!\,t^r,\qquad
[L_\infty]_B|_p=k!\,t^k.
$$

Their product is the restriction $[p]_B|_p=(-1)^r r!\,k!\,t^b$ of the ambient point class. A list of length zero gives the empty product one.

## Depends on

- [Simple Hurwitz numbers as integrals over the Hurwitz component of the branch locus](hurwitz-numbers-as-branch-morphism-integrals.md): the symmetric power and its linear subspace.
- [Equivariant Chow groups](../../../../../intersection-theory/equivariant-chow-groups-and-torus-localization/algebraic-equivariant-chow-models/equivariant-chow.md)
- [Character first Chern class](../../../../../intersection-theory/equivariant-chow-groups-and-torus-localization/equivariant-character-line-models/character-first-chern.md)

## Proof depends on

- The identification of effective divisors on the projective line with binary forms up to scalar.
- The equivariant self-intersection formula for a smooth closed embedding and the product formula for the top Chern class of a sum of character lines.

## Expansion

Check the source for the torus convention. Distinguish the normal weights of the linear condition from the tangent weights of the remaining branch points.

## Sources

- T. Graber and R. Vakil, *Hodge integrals and Hurwitz numbers via virtual localization*, DOI 10.1023/A:1021791611677.
