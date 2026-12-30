# Convexity and one-sided derivatives of the newsvendor cost

Let $D$ be a nonnegative real random variable with finite mean. For real unit costs
$h,b>0$ and a real order quantity $q\ge 0$, write $x^+=\max(x,0)$ and set

$$
C(q)=E\big[h(q-D)^+ + b(D-q)^+\big].
$$

This expected cost is finite and convex on $[0,\infty)$. Its right derivative at every
$q\ge 0$ and its left derivative at every $q>0$ are, respectively,

$$
C'_+(q)=(b+h)P(D\le q)-b,\qquad C'_-(q)=(b+h)P(D<q)-b.
$$

## Depends on

- [Period Cost](../bellman-costs-for-inventory-models/period-cost.md)
- [Expected Cost](../bellman-costs-for-inventory-models/expected-cost.md)

## Proof depends on

- [Dominated convergence theorem along a countably generated filter](../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)

## Sources

- R. Levi, R. O. Roundy and D. B. Shmoys, *Provably Near-Optimal Sampling-Based Policies for Stochastic Inventory Control Models*, Mathematics of Operations Research 32 (2007), [§2, p. 824, before §2.1](https://web.mit.edu/retsef/www/publications/refjour/1526-5471-2007-32-04-0821.pdf).
