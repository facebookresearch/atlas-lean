# An upper bound for the Gauss value of a product

Let $R$ be a semiring with identity. Let $v:R\to\mathbb R$ take nonnegative values, with $v(0)=0$, and assume that for all $x,y\in R$

$$
v(xy)=v(x)v(y),\qquad v(x+y)\le\max\{v(x),v(y)\}.
$$

For $c\ge0$, the weighted Gauss values of all $p,q\in R[X]$ satisfy

$$
G_c(pq)\le G_c(p)G_c(q).
$$

The coefficient function need not distinguish zero from nonzero elements.

For the definition of $G_c$, see [The weighted Gauss value of a polynomial](coefficient-maximum.md).

## Sources

- Robert L. Benedetto, [*Non-Archimedean Dynamics in Dimension One: Lecture Notes*](https://swc-math.github.io/aws/2010/2010BenedettoNotes-09Mar.pdf), 2010 Arizona Winter School, March 9 version, Proposition 3.21, p. 23, proof of (iii), which establishes the upper bound for a coefficient absolute value over a field. The weaker assumptions for this inequality are those of the pinned theorem.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Polynomial.gaussNorm_mul_le](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/GaussNorm.lean#L198 "Polynomial.gaussNorm_mul_le").
