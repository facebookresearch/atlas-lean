# Cauchy sample-mean invariance and absence of finite moments

For i.i.d. standard Cauchy observations, neither the mean nor the variance is finite and every sample mean $\bar{X}_m$ has the exact same $\mathrm{Cauchy}(0, 1)$ distribution for all $m \ge 1$, so averaging within blocks produces no variance reduction and Chebyshev's inequality does not apply.

Let $X_1, \dots, X_m$ ($m \ge 1$) be i.i.d. standard Cauchy random variables on $\mathbb{R}$ with Lebesgue density $f(x) = \frac{1}{\pi (1 + x^2)}$ and characteristic function $\varphi_X(t) = e^{-|t|}$ ($t \in \mathbb{R}$). Then:

1. **Divergence of absolute and second moments.** $\mathbb{E}[|X_1|] = \infty$ and $\mathbb{E}[X_1^2] = \infty$, so the finite-variance hypothesis of Chebyshev's inequality fails.
2. **Exact stability of sample means.** The empirical mean $\bar{X}_m = \frac{1}{m} \sum_{i=1}^m X_i$ has characteristic function

$$
\varphi_{\bar{X}_m}(t) = \bigl(\varphi_X(t / m)\bigr)^m = \bigl(e^{-|t|/m}\bigr)^m = e^{-|t|} \qquad \text{for all } t \in \mathbb{R},
$$

and therefore $\bar{X}_m$ follows the standard $\mathrm{Cauchy}(0, 1)$ law for every sample size $m \ge 1$.
3. **Sample-size-independent tail probabilities.** For every $m \ge 1$ and every $r > 0$,

$$
\mathbb{P}(|\bar{X}_m| > r) = 1 - \frac{2}{\pi} \arctan(r) = \frac{2}{\pi} \arctan\left(\frac{1}{r}\right),
$$

which is independent of $m$ and does not converge to $0$ as $m \to \infty$.

## Depends on

- [Characteristic function of a random variable](../../../../Probability/characteristic-functions/characteristic-functions-of-finite-measures/characteristic-function/characteristic-function-random-variable.md)
- [Chebyshev's inequality](../../../../Probability/moments/variances-and-covariances/chebyshev-s-inequality/meas-ge-le-variance-div-sq.md)

## Proof depends on

- [Characteristic function of a sum of independent random variables](../../../../Probability/characteristic-functions/independence-and-characteristic-functions/characteristic-function-independent-sum.md)

## Sources

- W. Feller, *An Introduction to Probability Theory and Its Applications*, Vol. II, 2nd ed., Wiley (1971), Chapter II.4 and Chapter VI.1.
- R. Durrett, *Probability: Theory and Examples*, 5th ed., Cambridge University Press (2019), Section 3.3, Example 3.3.10. <https://doi.org/10.1017/9781108591034>
