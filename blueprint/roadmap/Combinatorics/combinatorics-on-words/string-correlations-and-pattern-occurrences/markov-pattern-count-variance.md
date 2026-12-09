# Asymptotic variance of overlapping Markov pattern counts

Use the [overlapping Markov pattern-count model and generating functions](markov-pattern-count-generating-functions.md) with primitive transition matrix $P$, a fixed nonempty word $H$ of length $m$, and pattern probability $0<p<1$. Let $A_H$ be its weighted autocorrelation polynomial and $F_H$ its resolvent term. There are a constant $c_2\in\mathbb R$ and $0<\eta<1$ such that

$$
\operatorname{Var}O_n=nc_1+c_2+O(\eta^n),\qquad
c_1=p\bigl(2A_H(1)-1-(2m-1)p+2pF_H(1)\bigr).
$$

For independent letters $F_H=0$, and the affine variance formula is exact for $n\ge2m-1$, as in [exact variance in a Bernoulli text](pattern-occurrence-moments/variance-occurrences-bernoulli.md). The [exact mean](pattern-occurrence-moments/expected-occurrences-markov.md) is a separate result.

## Depends on

- [Generating functions for overlapping Markov pattern counts](markov-pattern-count-generating-functions.md): the model and $F_H$.

## Proof depends on

- [Perron–Frobenius theorem for primitive nonnegative matrices](../../../LinearAlgebra/special-matrices/perron-frobenius-theorem/perron-frobenius-for-primitive-nonnegative-matri.md): the spectral gap gives geometric convergence of $P^k$ to its stationary projection.

## Proof

Write $O_n$ as the sum of the match indicators at the $n-m+1$ offsets. For pairs of starts whose shifts are less than $m$, their covariance uses the corresponding overlap weight. For disjoint copies the covariance is the second-copy probability minus its stationary counterpart, multiplied by $p$; by the disjoint-copy formula and the spectral gap these covariances decay geometrically. Summing over pairs therefore gives an affine term in $n$ and a geometric tail. The overlap weights sum to $A_H(1)$ including the shift-zero term $1$; summing the deviations at disjoint shifts gives $p^2F_H(1)$. Together with the variance of a single match indicator these give the displayed slope.

## Sources

- M. Régnier and W. Szpankowski, *On Pattern Frequency Occurrences in a Markovian Sequence*, Algorithmica 22 (1998), 631–649, Theorem 2.2(i), equations (14), (15) and (19), <https://doi.org/10.1007/PL00009244> ([author copy](https://www.cs.purdue.edu/homes/spa/papers/frequency.ps)).
