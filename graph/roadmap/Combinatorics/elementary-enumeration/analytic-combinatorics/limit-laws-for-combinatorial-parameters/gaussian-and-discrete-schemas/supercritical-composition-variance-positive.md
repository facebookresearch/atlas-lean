# The variance coefficient for supercritical component counts is positive

Let $q(t)=\sum_{j\ge1}q_jt^j$ be the probability generating function of a random variable supported by $\mathbb Z_{\ge1}$, analytic at $1$ and nondegenerate, $v(q)>0$. Let $\rho(u)$ be the analytic solution near $u=1$ of $q(\rho(u))=1/u$ with $\rho(1)=1$, and set $B(u)=1/\rho(u)$. With $\mu=m(q)$ and $\sigma^2=v(q)$,

$$B(u)=1+\frac{u-1}{\mu}+\frac{q''(1)+2\mu-2\mu^2}{2\mu^3}(u-1)^2+O\bigl((u-1)^3\bigr),$$

so that $m(B)=1/\mu$ and $v(B)=\sigma^2/\mu^3>0$.

## Depends on

- [Probability generating function](../../../../../Probability/characteristic-functions/probability-generating-functions/pgf.md)
- [Logarithmic mean and variance coefficients](analytic-mean-and-variance.md)

## Proof depends on

None.

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§IX.6, Example IX.11, p. 655: the dual BGF $1/(1-ug(z))$, the expansion of $1/\rho(u)$, and $V(X_n)\sim n\sigma^2/\mu^3$, which checks the variability condition](https://ac.cs.princeton.edu/home/AC.pdf).
