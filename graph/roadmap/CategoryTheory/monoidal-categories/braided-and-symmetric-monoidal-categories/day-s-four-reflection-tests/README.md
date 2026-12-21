# Day's four reflection tests

Let $L:D\rightleftarrows C:R$ be an adjunction $L\dashv R$ with $R$ fully faithful, $D$ symmetric monoidal closed, and unit $u:1\to RL$. Write $[d,e]$ for the internal hom in $D$ and $1_e$ for the identity of $e$. The following four conditions are equivalent, each quantified over every $c\in C$ and every relevant $d,e\in D$: the unit at $[d,Rc]$ is invertible; precomposition by $u_d$ gives an isomorphism $[RLd,Rc]\to[d,Rc]$; $L(u_d\otimes 1_e)$ is invertible; and $L(u_d\otimes u_e)$ is invertible.

## Idea

The internal-hom test asks whether maps into reflected objects see any difference after reflection. Tensor–hom adjunction converts this into a test on tensoring the reflection unit.

## Statements

- [Day's four reflection tests](statement.md) (`CategoryTheory.Monoidal.Reflective.isIso_tfae`)
