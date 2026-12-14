# The variance coefficient for supercritical component counts is positive

Let $h(z)=\sum_{j\ge0}h_jz^j$ have nonnegative real coefficients, positive radius of convergence, $h(0)=0$, and aperiodic support. Take $a>0$ inside its disk of convergence and $R>0$ with $h(a)=R$. Define

$$q(t)=\frac{h(at)}{R}.$$

Then $q$ is the nondegenerate probability generating function of a positive integer-valued random variable. Let $b(u)$ be the analytic solution near $u=1$ of $u h(b(u))=R$ with $b(1)=a$, and set $B(u)=a/b(u)$. If $\mu=m(q)$ and $\sigma^2=v(q)$, then

$$m(B)=\frac1\mu,\qquad v(B)=\frac{\sigma^2}{\mu^3}>0.$$

## Depends on

- [Span and period of a coefficient support](../../rational-and-meromorphic-asymptotics/poles-and-periodicity/support-span.md)
- [Probability generating function](../../../../../Probability/characteristic-functions/probability-generating-functions/pgf.md)
- [Logarithmic mean and variance coefficients](analytic-mean-and-variance.md)

## Proof depends on

- [The pole of a supercritical composition moves analytically](supercritical-composition-moving-pole.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§IV.6.1, Definition IV.5, p. 266; §IX.6, Proposition IX.7 and its component-count formula, pp. 652–653; Example IX.11 and its dual probability-generating-function calculation, p. 655](https://ac.cs.princeton.edu/home/AC.pdf).
