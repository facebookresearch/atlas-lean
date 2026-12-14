# Off-axis decrease on the saddle circle of a large power

Let $B(z)=\sum_{j\ge0}b_jz^j$ be analytic at $0$, with nonnegative coefficients, $b_0>0$ and $\gcd\{j:b_j>0\}=1$, and let $R\in(0,+\infty]$ be its radius of convergence. Fix $r\in(0,R)$. Then $|B(re^{i\theta})|<B(r)$ for $0<|\theta|\le\pi$, and there is an angle $\theta_1\in(0,\pi)$ such that

$$|B(re^{i\theta})|\le|B(re^{i\theta_1})|\qquad\text{for all }\theta\in[\theta_1,\pi],$$

while $\theta\mapsto|B(re^{i\theta})|$ is strictly decreasing on $[0,\theta_1]$.

## Depends on

None.

## Proof depends on

- [Equality in the radial bound for a nonnegative series](../../rational-and-meromorphic-asymptotics/poles-and-periodicity/radial-equality-nonnegative-series.md)
- [The period of a support is the gcd of its gaps](../../rational-and-meromorphic-asymptotics/poles-and-periodicity/support-period-gcd.md)
- [Angular Taylor expansion of the logarithm](logarithm-on-coefficient-circle.md)
- [Mean and variance of the Boltzmann size](boltzmann-size-moments.md)

## Proof outline

The strict inequality off the positive axis is the Daffodil Lemma for an aperiodic series with nonnegative coefficients. Near $\theta=0$, $|B(re^{i\theta})|$ is infinitely differentiable and its Taylor expansion has no linear term. The second derivative of its logarithm at zero is the negative of the tilted variance, which is positive. For $r$ restricted to a fixed compact subinterval of $(0,R)$, compactness of that subinterval makes the quadratic decrease uniform near zero, and compactness of its product with the angles away from zero gives a uniform strict gap there.

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§VIII.8.2, proof of Theorem VIII.8, first paragraph, p. 588; §IV.6.1, Lemma IV.1 (the Daffodil Lemma), pp. 266–267](https://ac.cs.princeton.edu/home/AC.pdf).
