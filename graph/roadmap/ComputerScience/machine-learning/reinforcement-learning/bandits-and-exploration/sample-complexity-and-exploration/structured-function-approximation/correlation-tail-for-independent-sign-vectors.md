# Correlation tail for independent sign vectors

Let $n\ge1$ be an integer. Choose $\varepsilon$ and $\delta$ independently and
uniformly from $\{-1,1\}^n$. Set $u=\varepsilon/\sqrt n$ and $v=\delta/\sqrt n$,
using the Euclidean inner product on $\mathbb R^n$.

The coordinate products $Z_i=\varepsilon_i\delta_i$ for $1\le i\le n$ are
independent uniform signs. For every real $\gamma>0$,

$$
\Pr\!\left(|\langle u,v\rangle|\ge\gamma\right)
=\Pr\!\left(\left|\frac1n\sum_{i=1}^n Z_i\right|\ge\gamma\right)
\le 2\exp(-n\gamma^2/2).
$$

The threshold is included. At $\gamma=1$ the event is exactly $v=u$ or
$v=-u$. For $\gamma>1$ it is empty.

## Depends on

- [Uniform distribution on a finite type](../../../../../../Probability/distributions/discrete/discrete-uniform-distribution/uniform-fintype.md)
- [Independent random variables](../../../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)
- [Real square root](../../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt.md)

## Proof depends on

- [Probabilities under a finite uniform law](../../../../../../Probability/distributions/discrete/discrete-uniform-distribution/to-measure-uniform-fintype-apply.md)
- [Uniform measure on a finite product](../../../../../../Probability/distributions/discrete/discrete-uniform-distribution/uniform-measure-on-a-finite-product.md)
- [Two-sided Hoeffding inequality for averages of bounded variables](../../../../../../Probability/concentration-inequalities/hoeffding-s-inequality/measure-real-abs-avg-sub-ge-le.md)

## Expansion

Identify the joint law of the product signs and keep equality in the tail event.

## Sources

The sign-vector statement is derived here, with the finite uniform law and
the two-sided average bound linked above.
