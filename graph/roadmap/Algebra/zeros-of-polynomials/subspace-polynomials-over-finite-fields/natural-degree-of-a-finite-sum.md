# Uniform degree bound for a finite sum of polynomials

Let $R$ be a semiring, $S$ a finite subset of an index set $I$, and $f:I\to R[X]$. Write $\deg_0$ for polynomial degree with the zero polynomial assigned degree zero. For a nonnegative integer $n$, if $\deg_0 f(i)\le n$ for every $i\in S$, then

$$
\deg_0\left(\sum_{i\in S}f(i)\right)\le n.
$$

The sum for $S=\varnothing$ is zero.

## Sources

- Mathlib: [Polynomial.natDegree_sum_le_of_forall_le](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/BigOperators.lean#L65 "Polynomial.natDegree_sum_le_of_forall_le").
