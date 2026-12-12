# At positive weight the Gauss value detects zero

Let $R$ be a semiring with identity. Suppose $v:R\to\mathbb R$ takes nonnegative values and satisfies $v(x)=0$ exactly when $x=0$. For each real $c>0$ and every polynomial $p\in R[X]$,

$$
G_c(p)=0\quad\Longleftrightarrow\quad p=0.
$$

Here $G_c$ is the maximum of the weighted coefficient values on the support, defined as zero for the zero polynomial. No multiplicative law for $v$ is assumed.

## Sources

- Robert L. Benedetto, [*Non-Archimedean Dynamics in Dimension One: Lecture Notes*](https://swc-math.github.io/aws/2010/2010BenedettoNotes-09Mar.pdf), 2010 Arizona Winter School, March 9 version, Proposition 3.21(i) and (6), p. 23, for the non-Archimedean field norm on disks of positive radius, applied to polynomials. The semiring and zero-detecting coefficient function are the pinned generality.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Polynomial.gaussNorm_eq_zero_iff](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/GaussNorm.lean#L127 "Polynomial.gaussNorm_eq_zero_iff").
