# Signed summation by parts with adjacent denominators

Let $a$ be a nonzero real number and $Q$ a real polynomial nonzero at every nonnegative integer. Give the integer $x\ge0$ weight

$$
w_x=\frac{a^x}{x!\,Q(x)Q(x+1)}.
$$

For $x\ge0$ put

$$
B_x=-a\frac{Q(x)}{Q(x+1)},\qquad D_x=-x\frac{Q(x+1)}{Q(x)}.
$$

For a real sequence $h$ on the nonnegative integers define

$$
(L_h p)(x)=B_x p(x+1)+h_xp(x)+D_x p(x-1),
$$

omitting the last term at zero.

For real polynomials $p,q$ and every integer $N\ge0$ one has

$$
\sum_{x=0}^N w_x\big((L_h p)(x)q(x)-p(x)(L_h q)(x)\big)
=-\frac{a^{N+1}}{N!\,Q(N+1)^2}\big(p(N+1)q(N)-p(N)q(N+1)\big).
$$

The right side tends to zero and $\sum_{x\ge0}|w_xp(x)q(x)|$ converges. In particular, if $L_hp=\lambda p$ and $L_hq=\mu q$ on the nonnegative integers with $\lambda\ne\mu$, then $\sum_{x\ge0}w_xp(x)q(x)=0$. No sign condition on $w$ is needed.

## Depends on

- [Polynomials in one variable](../../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md) over the reals.
- A polynomial acts here as the sequence of its values at the nonnegative integers.

## Proof depends on

- Finite sums of consecutive differences telescope.
- The absolute value of a nonconstant real polynomial tends to infinity at positive infinity. A polynomial of degree at most $d$ is bounded in absolute value by $C(1+x)^d$ for some $C$ on $x\ge0$.
- [The ratio test for an absolute value](../../../../Analysis/sequences-and-series/convergence/convergence-tests/a-geometric-ratio-bound-gives-cauchy-partial-sum/the-ratio-test-for-an-absolute-value.md) and completeness of the real numbers.

## Expansion

Check the starting index and the placement of the adjacent factors against the source. Use $w_x B_x=w_{x+1}D_{x+1}$ and $D_0=0$. Cancel the diagonal before passing to a limit: no growth assumption is made on $h$. Bound the reciprocals of $Q$ on the nonnegative integers, including the finite initial segment, and compare with a polynomial times $|a|^x/x!$.

## Sources

- Antonio J. Durán, *Exceptional Charlier and Hermite orthogonal polynomials*, Journal of Approximation Theory 182 (2014), 29–58, DOI 10.1016/j.jat.2014.03.004, for the Charlier setting. The boundary computation applies to arbitrary $Q$ as above.
