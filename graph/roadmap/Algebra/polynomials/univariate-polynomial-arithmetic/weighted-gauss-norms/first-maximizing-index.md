# The first coefficient attaining the Gauss value

Let $R$ be a semiring with identity, let $v:R\to\mathbb R$ be nonnegative with $v(0)=0$, and let $c\ge0$ be real. For $p=\sum_i a_i X^i\in R[X]$, write $G_c(p)$ for the maximum of $v(a_i)c^i$ over the nonzero coefficients, with $G_c(0)=0$. There is an index $i\in\mathbb N$ such that

$$
v(a_i)c^i=G_c(p),\qquad v(a_j)c^j<G_c(p)\quad\text{for every } j<i.
$$

The first index is taken among all nonnegative integers, not just the support of a nonzero polynomial.

## Sources

- Robert L. Benedetto, [*Non-Archimedean Dynamics in Dimension One: Lecture Notes*](https://swc-math.github.io/aws/2010/2010BenedettoNotes-09Mar.pdf), 2010 Arizona Winter School, March 9 version, Proposition 3.21, p. 23, proof after (6), where the least indices attaining the two coefficient maxima are used for functions over the complete algebraically closed valued field. The standalone semiring assertion and its degenerate cases are from the pin.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Polynomial.exists_min_eq_gaussNorm](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/GaussNorm.lean#L158 "Polynomial.exists_min_eq_gaussNorm").
