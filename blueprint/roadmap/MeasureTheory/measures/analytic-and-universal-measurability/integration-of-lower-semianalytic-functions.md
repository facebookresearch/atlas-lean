# Integrating a lower semianalytic function against a stochastic kernel

Let $X$ and $Y$ be Polish spaces, let $f : X \times Y \to [-\infty, \infty]$ be [lower semianalytic](semianalytic-functions.md), and let $q(dy \mid x)$ be a Borel-measurable [stochastic kernel](universally-measurable-stochastic-kernels.md) on $Y$ given $X$. Then the function $\lambda : X \to [-\infty, \infty]$,

$$\lambda(x) = \int f(x, y) \, q(dy \mid x),$$

is lower semianalytic, where each integral is taken through the completion of $q(\cdot \mid x)$ with the convention $\int f = \int f^+ - \int f^-$ and $\infty - \infty = \infty$.

## Depends on

- [Lower and upper semianalytic functions](semianalytic-functions.md)
- [Universally measurable stochastic kernels](universally-measurable-stochastic-kernels.md)

## Proof depends on

- [Projection theorem for semianalytic functions](projection-theorem-for-semianalytic-functions.md)

## Expansion

The proof first treats $f \ge 0$, approximating $f$ from below by $f_n = \min\{n, f\}$ and those by lower semianalytic functions taking finitely many values, whose integrals are expressed through the measures of analytic sets $\{p : p(A) \ge c\}$; it then splits a general $f$ into positive and negative parts. A good expansion links pages for the analyticity of $\{p \in \mathcal P(X) : p(A) \ge c\}$ for analytic $A$ (Proposition 7.43), the analyticity of preimages of analytic sets under Borel maps (the Borel-image page), and the closure of lower semianalytic functions under monotone limits and sums (Lemma 7.30).

## Sources

- D. P. Bertsekas and S. E. Shreve, *Stochastic Optimal Control: The Discrete Time Case*, Academic Press, 1978 (republished by Athena Scientific, 1996), <https://web.mit.edu/dimitrib/www/soc.html>: Section 7.7, Proposition 7.48 and its proof (book pp. 180–181), with the integral convention of Section 7.7 (book p. 173). The source states this for Borel spaces; this page states it for Polish spaces.
