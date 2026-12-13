# Smooth inverse-function schema

Let $y$ be a complex function analytic at $0$. It belongs to the smooth inverse-function schema when there is a function $\phi(u)=\sum_{j\ge0}\phi_ju^j$, analytic at $0$ with radius of convergence $R\in(0,+\infty]$, such that $y(z)=z\,\phi(y(z))$ for all $z$ near $0$, and $\phi$ satisfies:

- every coefficient $\phi_j$ is a nonnegative real number, $\phi_0=\phi(0)\ne0$, and $\phi$ is not of the form $\phi_0+\phi_1u$;
- the characteristic equation $\phi(\tau)-\tau\phi'(\tau)=0$ has a solution $\tau$ with $0<\tau<R$.

The schema is aperiodic when the coefficient sequence $(\phi_j)_{j\ge0}$ is aperiodic. A combinatorial class belongs to the schema when its ordinary or exponential generating function does.

## Depends on

- [Counting sequence of a combinatorial class](../../symbolic-methods-and-marked-parameters/ordinary-symbolic-method/counting-sequence.md)
- [Exponential generating function of a labelled class](../../symbolic-methods-and-marked-parameters/labelled-symbolic-method/exponential-generating-function.md)
- [Holomorphic Germs At](../../../../../Analysis/complex-analysis/several-complex-variables/rings-of-convergent-power-series/holomorphic-germs-at.md)
- [Span and period of a coefficient support](../../rational-and-meromorphic-asymptotics/poles-and-periodicity/support-span.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§VII.3, Definition VII.3, conditions (20)–(21) and the aperiodic case, p. 453](https://ac.cs.princeton.edu/home/AC.pdf).
- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§IV.6.1, Definition IV.5, p. 266](https://ac.cs.princeton.edu/home/AC.pdf).
