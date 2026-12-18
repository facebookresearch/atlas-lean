# Merton optimal consumption and portfolio rules

Work in the [Merton continuous-time market](merton-continuous-time-market.md) with interest rate $r$, drift vector $\mu$ and covariance matrix $\Sigma=\sigma\sigma^{\top}$, and write

$$
\theta^2=(\mu-r\mathbf{1})^{\top}\Sigma^{-1}(\mu-r\mathbf{1})
$$

for the squared market price of risk.

**Theorem (Merton, 1969 and 1971).** Suppose the investor has constant relative risk aversion $\gamma>0$ and discount rate $\delta$, and maximizes expected discounted utility of consumption over an infinite horizon. Set

$$
\nu=\frac{1}{\gamma}\Bigl(\delta-(1-\gamma)\Bigl(r+\frac{\theta^2}{2\gamma}\Bigr)\Bigr)
$$

and assume $\nu>0$. Then the optimal policy invests the constant vector of wealth fractions

$$
\frac{\pi^*_t}{X_t}=\frac{1}{\gamma}\,\Sigma^{-1}(\mu-r\mathbf{1})
$$

in the risky assets and consumes the constant fraction $\nu$ of wealth, $c^*_t=\nu X_t$. The value function is $V(x)=\nu^{-\gamma}x^{1-\gamma}/(1-\gamma)$ for $\gamma\ne 1$, and for logarithmic utility, $\gamma=1$, where $\nu=\delta$, it is

$$
V(x)=\frac{\log(\delta x)}{\delta}+\frac{1}{\delta^2}\Bigl(r+\frac{\theta^2}{2}-\delta\Bigr).
$$

On a finite horizon $T\lt\infty$ with constant relative risk aversion utility of consumption and the bequest function $U_T(x)=\varepsilon^\gamma x^{1-\gamma}/(1-\gamma)$ for $\gamma\ne 1$, or $U_T(x)=\varepsilon\log x$ for $\gamma=1$, with the same $\gamma$ and some $\varepsilon\ge 0$ (allowing terminal wealth $X_T\ge 0$ when $\varepsilon=0$ and requiring $X_T>0$ when $\varepsilon>0$), the optimal portfolio fractions are the same constant vector and optimal consumption is proportional to wealth with a deterministic time-dependent rate.

In particular, with a single risky asset of drift $\mu$ and volatility $\sigma$, the optimal risky fraction is the Merton ratio $(\mu-r)/(\gamma\sigma^2)$, and every investor with constant relative risk aversion holds the risky assets in the same proportions $\Sigma^{-1}(\mu-r\mathbf{1})$, so that the risky portfolio separates from the risk-aversion choice.

## Depends on

- [Merton continuous-time market](merton-continuous-time-market.md)

## Proof depends on

- [Multidimensional Itô formula and covariation](../../../../Probability/stochastic-calculus/it-s-formula/multidimensional-ito-formula-and-covariation.md)

## Expansion

The theorem is to be broken into the following child statements.

- Hamilton–Jacobi–Bellman equation: for constant relative risk aversion on the infinite horizon, the stated $V$ solves

    $$
    \delta V(x)=\sup_{c\ge 0,\ \pi\in\mathbb{R}^d}\Bigl(U(c)+\bigl(rx+\pi^{\top}(\mu-r\mathbf{1})-c\bigr)V'(x)+\tfrac{1}{2}\pi^{\top}\Sigma\pi\,V''(x)\Bigr),
    $$

    with pointwise maximizers $c=(V')^{-1/\gamma}$ and $\pi=-\Sigma^{-1}(\mu-r\mathbf{1})V'/V''$.
- Verification theorem on the infinite horizon: for every admissible policy, Itô's formula applied to $e^{-\delta t}V(X_t)$, a localization and a transversality argument that uses $\nu>0$ show that the expected utility is at most $V(x)$, with equality for the stated feedback policy.
- Logarithmic utility: the value function for $\gamma=1$, with $\nu=\delta$.
- Finite horizon: the time-dependent Hamilton–Jacobi–Bellman equation with the bequest as terminal condition, its solution, the constant optimal portfolio fractions and the deterministic time-dependent consumption rate.
- Mutual-fund separation: the single-asset Merton ratio $(\mu-r)/(\gamma\sigma^2)$ and the common risky proportions $\Sigma^{-1}(\mu-r\mathbf{1})$.

## Sources

- Robert C. Merton, "Lifetime portfolio selection under uncertainty: the continuous-time case", *The Review of Economics and Statistics* 51(3):247–257, 1969, [doi:10.2307/1926560](https://doi.org/10.2307/1926560).
- Robert C. Merton, "Optimum consumption and portfolio rules in a continuous-time model", *Journal of Economic Theory* 3(4):373–413, 1971, [doi:10.1016/0022-0531(71)90038-x](https://doi.org/10.1016/0022-0531(71)90038-x).
