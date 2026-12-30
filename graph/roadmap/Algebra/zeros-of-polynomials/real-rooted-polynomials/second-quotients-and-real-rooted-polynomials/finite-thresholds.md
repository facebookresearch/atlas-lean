# Finite thresholds for the second quotients

For each integer $r\ge1$, $b_{2r}$ is the unique positive real solution of

$$2\sum_{j=1}^{r} b_{2r}^{-j^2/2}=1.$$

In particular $b_2=4$. The index is twice the number of terms: $b_{2n+2}$ uses the sum ending at $n+1$, not the sum ending at $n$.

## Depends on

- [Real powers](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/README.md)

## Proof depends on

- [Continuity and strict decrease of the threshold sum](threshold-sum-decrease.md), for uniqueness on the whole positive axis.
- [Values of the threshold sum at 1, 4 and 9](threshold-sum-bounds.md), for the interval containing a solution and for $b_2$.
- [Intermediate value theorem](../../../../Analysis/real-functions/continuity-and-functional-equations/continuity-on-intervals/intermediate-value-theorem.md), applied to $1/2-S_r$ on $[1,9]$. Equivalently, the [unique root of a decreasing function](../../../../Analysis/numerical-analysis/interval-arithmetic-and-certified-computation/certified-numerical-analysis/exists-unique-root-of-strict-anti-on.md) applies to $S_r-1/2$ on that interval.

## Sources

- K. Bielenova, H. Nazarenko and A. Vishnyakova, [*A sufficient condition for a complex polynomial to have only simple zeros and an analog of Hutchinson’s theorem for real polynomials*](https://arxiv.org/pdf/2207.08108v1), Math. Inequal. Appl. 26 (2023), 69–82; arXiv:2207.08108v1, §1, (4)–(5), p. 3, for the finite constants and the first value (not read; unverified).

Existence, uniqueness and the value at $r=1$ are derived here using only finite sums.
