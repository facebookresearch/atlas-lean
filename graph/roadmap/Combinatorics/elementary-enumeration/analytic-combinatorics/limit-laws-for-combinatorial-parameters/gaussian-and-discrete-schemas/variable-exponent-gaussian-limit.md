# Gaussian limit law under a variable singular exponent

Let $F(z,u)=\sum_{n,k\ge0}f_{n,k}z^nu^k$ be analytic at $(0,0)$ with $f_{n,k}\ge0$. Let $\rho,r,\epsilon,A,B,\alpha,C$ and $Q$ satisfy the hypotheses of the [uniform coefficient estimate under a variable singular exponent](variable-exponent-uniform-coefficients.md), with $\alpha(1)\in\mathbb R\setminus\{0,-1,-2,\ldots\}$, and suppose that for all sufficiently large $n$ the rows $f_n(u)=\sum_{k\ge0}f_{n,k}u^k$ converge on a common neighbourhood of $u=1$ and there equal the Taylor coefficients $[z^n]\bigl(A(z,u)+B(z,u)(1-z/\rho)^{-\alpha(u)}Q(z)^{-\alpha(u)}\bigr)$. Assume the variability condition $\alpha'(1)+\alpha''(1)>0$.

**Theorem (Flajolet–Sedgewick, Theorem IX.11).** For all large $n$, let $X_n$ have [probability generating function](../../../../../Probability/characteristic-functions/probability-generating-functions/pgf.md) $f_n(u)/f_n(1)$. Its mean $\mu_n$ and variance $\sigma_n^2$ satisfy

$$
\mu_n\sim\alpha'(1)\log n,\qquad \sigma_n^2\sim\bigl(\alpha'(1)+\alpha''(1)\bigr)\log n\qquad(n\longrightarrow\infty),
$$

and $\mathbb P\bigl((X_n-\mu_n)/\sigma_n\le x\bigr)=\Phi(x)+O\bigl((\log n)^{-1/2}\bigr)$ uniformly for real $x$, where $\Phi$ is the [standard normal distribution function](../../../../../Probability/central-limit-theorems/berry-esseen-theorem/kolmogorov-distance/normal-cdf.md).

## Depends on

- [Probability generating function](../../../../../Probability/characteristic-functions/probability-generating-functions/pgf.md)
- [Standard normal CDF](../../../../../Probability/central-limit-theorems/berry-esseen-theorem/kolmogorov-distance/normal-cdf.md)
- [Uniform coefficient estimate under a variable singular exponent](variable-exponent-uniform-coefficients.md)

## Proof depends on

- [Uniform coefficient estimate under a variable singular exponent](variable-exponent-uniform-coefficients.md)
- [Quantitative normal convergence for quasi-powers](quasi-power-normal-limit.md)
- [Mean and variance under a quasi-power approximation](quasi-power-moments.md)

## Proof outline

By (57) and the non-negativity of the coefficients, $f_n(1)>0$ for all large $n$, so this probability generating function is defined. By the uniform coefficient estimate, $f_n(u)/f_n(1)$ is a quasi-power $A(u)B(u)^{\log n}(1+O(n^{-1/2}))$ with $B(u)=e^{\alpha(u)-\alpha(1)}$, uniformly near $u=1$, "thus, the Quasi-powers Theorem applies and the law is Gaussian in the limit" (proof of Theorem IX.11).

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, first edition, Cambridge University Press, 2009: §IX.7.1, Theorem IX.11 and its proof, printed pp. 669–670; §IX.5, Theorem IX.8, (28)–(30), printed pp. 645–646. [Author PDF](https://ac.cs.princeton.edu/home/AC.pdf).
- Flajolet and Sedgewick, [book errata](https://ac.cs.princeton.edu/errata/), p. 670: $\alpha(1)\in\mathbb R$ should be assumed.
- Flajolet and Sedgewick, [Proposition III.1, (8)–(9), printed p. 157; §IX.1, the horizontal coefficient series and its normalisation, printed p. 617](https://ac.cs.princeton.edu/home/AC.pdf).
