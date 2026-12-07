# Second moments of the Galton–Watson martingale

Take a Galton–Watson process starting from one root with offspring count $L$,
mean $m>1$, and finite variance $\sigma^2=\operatorname{Var}(L)$. Let $Z_n$ be
the size of generation $n$, and let $W_n=Z_n/m^n$ and $W$ be its
[normalized martingale and almost-sure limit](normalized-galton-watson-martingale.md).
For every $n\ge0$,

$$\operatorname{Var}(W_n)=\frac{\sigma^2(1-m^{-n})}{m(m-1)}.$$

Moreover, $W_n\to W$ in $L^2$, $\mathbb E W=1$, and
$\operatorname{Var}(W)=\sigma^2/[m(m-1)]$. For Poisson offspring with mean
two, these variances are $1-2^{-n}$ and $1$, respectively.

## Depends on

- [Normalized Galton–Watson martingale](normalized-galton-watson-martingale.md)

## Proof depends on

- [The Lp martingale convergence theorem](../../martingales/martingale-convergence-theorems/tendsto-e-lp-norm-limit-process-of-e-lp.md)

## Expansion

Let $\mathcal F_n$ record the tree through generation $n$. Conditional on
$\mathcal F_n$, the size $Z_{n+1}$ is the sum of $Z_n$ independent copies of
$L$, so its conditional mean is $mZ_n$ and its conditional variance is
$\sigma^2 Z_n$. The corresponding conditional second moment is
$\sigma^2 Z_n+m^2 Z_n^2$. Starting from $Z_0=1$, taking expectations gives
square integrability of each $Z_n$ by induction. Total variance and
$\mathbb E Z_n=m^n$ then give

$$\operatorname{Var}(Z_{n+1})=m^2\operatorname{Var}(Z_n)+\sigma^2m^n.$$

Dividing by $m^{2n+2}$ gives
$\operatorname{Var}(W_{n+1})-\operatorname{Var}(W_n)=\sigma^2m^{-n-2}$.
Starting with deterministic $W_0=1$ and summing the geometric series gives
the formula. Since $\mathbb E W_n=1$ and the variances are uniformly bounded,
the martingale is bounded in $L^2$. Its $L^2$ limit agrees with its almost-sure
limit, so the first and second moments converge to those of $W$. Substituting
$m=\sigma^2=2$ gives the stated Poisson example.

## Sources

- R. Lyons and Y. Peres, *Probability on Trees and Networks*, corrected edition of August 19, 2026, <https://rdlyons.pages.iu.edu/prbtree/book.pdf>, Section 5.1, equation (5.1), Proposition 5.5 and the finite-second-moment remark after the Kesten–Stigum statement (pp. 134–137), and Exercise 5.27 (p. 170) on bounded second moments and $L^2$ convergence. The explicit variance recursion is derived above from the conditional offspring sum in (5.1).
