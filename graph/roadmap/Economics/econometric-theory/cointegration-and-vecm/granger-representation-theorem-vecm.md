# Granger representation theorem and vector error-correction equivalence

For a $\mathrm{VAR}(k)$ process $X_t \in \mathbb{R}^p$ whose error-correction impact matrix factors as $\Pi = \alpha \beta^\top$ of rank $r \in \{1, \dots, p - 1\}$, $\Delta X_t$ and $\beta^\top X_t$ admit stationary $I(0)$ initializations if and only if $\alpha_\perp^\top \Gamma \beta_\perp$ is nonsingular, yielding an exact common-trends decomposition.

Consider the $p$-dimensional $\mathrm{VAR}(k)$ model ($k \ge 1$, $p \ge 2$) written in **vector error-correction (VECM)** form with lag polynomial $A(z) = I_p - \sum_{j=1}^{k} A_j z^j$:

$$
\Delta X_t = \Pi X_{t-1} + \sum_{j=1}^{k-1} \Gamma_j \Delta X_{t-j} + \varepsilon_t,
$$

where $\Pi = -A(1) = \sum_{j=1}^{k} A_j - I_p$, $\Gamma_j = -\sum_{i=j+1}^{k} A_i$, $\Gamma = I_p - \sum_{j=1}^{k-1} \Gamma_j$, and $\varepsilon_t$ is i.i.d. mean-zero white noise with covariance $\Sigma \succ 0$. Assume every root of $\det A(z) = 0$ satisfies $|z| > 1$ or $z = 1$.

**Theorem (Engle–Granger 1987; Johansen 1991, Theorem 4.2).** Suppose $\Pi = \alpha \beta^\top$ where $\alpha, \beta \in \mathbb{R}^{p \times r}$ have full column rank $r \in \{1, \dots, p - 1\}$, and let $\alpha_\perp, \beta_\perp \in \mathbb{R}^{p \times (p - r)}$ be orthogonal complements ($\alpha^\top \alpha_\perp = 0$, $\beta^\top \beta_\perp = 0$). Then $\Delta X_t$ and $\beta^\top X_t$ can be given initial distributions such that both are stationary $I(0)$ (making $\{X_t\}$ an $I(1)$ process with cointegrating matrix $\beta$) if and only if the $(p - r) \times (p - r)$ matrix $\alpha_\perp^\top \Gamma \beta_\perp$ is nonsingular. Under this condition, $X_t$ admits the **Granger common-trends representation**

$$
X_t = C \sum_{i=1}^{t} \varepsilon_i + C_1(L) \varepsilon_t + X_0^*, \qquad C = \beta_\perp \bigl(\alpha_\perp^\top \Gamma \beta_\perp\bigr)^{-1} \alpha_\perp^\top,
$$

where $C_1(L) \varepsilon_t$ is stationary, $X_0^*$ depends on initial values with $\beta^\top X_0^* = 0$, and $\beta^\top C = 0$ eliminates the $p - r$ common stochastic trends.

**Proof sketch.** Expanding $A(z)$ around $z = 1$ using the identity $A(z) = -z \alpha \beta^\top + (1 - z) \Gamma + (1 - z)^2 R(z)$ and projecting onto the direct-sum bases $[\beta, \beta_\perp]$ and $[\alpha, \alpha_\perp]$ shows that $A(z)^{-1}$ has a simple pole at $z = 1$ with $\lim_{z \to 1}(1 - z) A(z)^{-1} = C$ (residue $-C$) if and only if $\alpha_\perp^\top \Gamma \beta_\perp$ is invertible; multiplying on the left by $\beta^\top$ cancels the pole and yields stationarity of $\beta^\top X_t$ once $\beta^\top X_0^* = 0$.

## Depends on

- [Integrated vector processes and Engle–Granger cointegration](integrated-processes-and-cointegration.md)

## Proof depends on

- [Integrated vector processes and Engle–Granger cointegration](integrated-processes-and-cointegration.md)
- [Exponential stability of linear difference equations](../../../Analysis/ordinary-differential-equations/stability-and-bifurcation/stability-of-linear-systems/asymptotic-stability-linear-difference-equations.md)

## Sources

- Robert F. Engle and C. W. J. Granger, "Co-Integration and Error Correction: Representation, Estimation, and Testing", *Econometrica* 55(2):251–276, 1987, [doi:10.2307/1913236](https://doi.org/10.2307/1913236), Section 3 (Granger Representation Theorem, pp. 255–256).
- Søren Johansen, "Estimation and Hypothesis Testing of Cointegration Vectors in Gaussian Vector Autoregressive Models", *Econometrica* 59(6):1551–1580, 1991, [doi:10.2307/2938278](https://doi.org/10.2307/2938278), Section 4, Theorem 4.2 (pp. 1559–1561).
