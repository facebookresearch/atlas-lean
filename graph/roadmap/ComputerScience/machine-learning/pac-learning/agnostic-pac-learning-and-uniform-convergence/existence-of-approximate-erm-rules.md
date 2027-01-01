# Existence of approximate empirical risk minimizers on all samples

Let $C$ be a nonempty hypothesis class and $Z$ a measurable space of
examples. Let $\ell$ be a real loss with $\ell(h,z)\ge 0$ for $h\in C$
and $z\in Z$, and write $L_S(h)$ for the empirical risk of $h$ on $S$.

For every integer $m\ge 1$ and real $\eta>0$ there exists a map
$A\colon Z^m\to C$ such that

$$
L_S(A(S))\le L_S(h)+\eta
\qquad\text{for all }S\in Z^m\text{ and }h\in C.
$$

The same map works for all distributions. No measurability of $A$ or
attainment of the empirical risk infimum is required.

## Depends on

- [Empirical risk](../../generalization-bounds-and-concentration/empirical-risk.md)

## Proof depends on

- [The empirical risk is the inverse-size sample sum](../empirical-risk-minimization/empirical-risk-eq-inv-mul-sum.md)
- [Lower bounds pass to the infimum](../../../../Order/lattices-boolean-algebras/complete-lattices-and-infinite-joins/lower-bounds-pass-to-the-infimum.md)

## Expansion

Check that every sample gives a nonempty set of empirical risks bounded
below by zero. Verify selection within strictly positive tolerance of
each infimum, including when there is no exact minimizer.

## Sources

The result is derived here from the linked empirical risk definition.
