# Proportional-asymptotic double descent for isotropic ridgeless regression

As $n, p \to \infty$ with aspect ratio $p / n \to \gamma \in (0, \infty) \setminus \{1\}$, the excess risk of isotropic ridgeless regression converges almost surely to $\sigma^2 \gamma/(1-\gamma)$ for $\gamma < 1$ and $r^2(1-1/\gamma) + \sigma^2/(\gamma-1)$ for $\gamma > 1$.

Consider a sequence of linear regression problems with $n, p \to \infty$ and aspect ratio $p / n \to \gamma \in (0, \infty) \setminus \{1\}$. Suppose the entries of $X \in \mathbb{R}^{n \times p}$ are i.i.d. mean-zero, unit-variance random variables with finite $(4 + \delta)$-th moment for some $\delta > 0$ (finite fourth moment suffices for $\gamma < 1$; alternatively, uniformly bounded moments of all orders), the noise vector $\varepsilon$ is independent of $X$ and has independent mean-zero entries of variance $\sigma^2 > 0$, and the deterministic true parameter satisfies $\|\beta^*\|_2^2 = r^2 \ge 0$.

Then the conditional excess risk $R_X(\hat{\beta}_{\mathrm{MN}}; \beta^*)$ converges almost surely to the deterministic double-descent curve

$$
\lim_{n, p \to \infty} R_X(\hat{\beta}_{\mathrm{MN}}; \beta^*) =
\begin{cases}
\sigma^2 \dfrac{\gamma}{1 - \gamma}, & \text{if } 0 < \gamma < 1, \\[8pt]
r^2 \left(1 - \dfrac{1}{\gamma}\right) + \sigma^2 \dfrac{1}{\gamma - 1}, & \text{if } \gamma > 1.
\end{cases}
$$

The curve diverges as $\gamma \to 1$ from either side. In the overparameterized branch $\gamma > 1$:

- when $r > \sigma$ ($\mathrm{SNR} = r^2 / \sigma^2 > 1$), the risk attains a unique local minimum on $(1, \infty)$ at $\gamma^* = r / (r - \sigma)$, i.e. $\sqrt{\mathrm{SNR}} / (\sqrt{\mathrm{SNR}} - 1)$;
- when $r \le \sigma$ ($\mathrm{SNR} \le 1$), the risk decreases strictly on $(1, \infty)$ toward $r^2$ as $\gamma \to \infty$.

The proof evaluates the Stieltjes transform of the Marchenko–Pastur limiting spectral distribution of $\frac{1}{n} X^\top X$ as $z \uparrow 0$.

## Depends on

- [Minimum-norm ridgeless linear regression estimator](minimum-norm-interpolating-linear-estimator.md)
- [Finite-sample bias–variance decomposition of ridgeless regression](finite-sample-bias-variance-of-ridgeless-regression.md)

## Proof depends on

- [Minimum-norm ridgeless linear regression estimator](minimum-norm-interpolating-linear-estimator.md)
- [Finite-sample bias–variance decomposition of ridgeless regression](finite-sample-bias-variance-of-ridgeless-regression.md)
- [Exact finite-sample double descent for isotropic Gaussian regression](isotropic-gaussian-ridgeless-exact-variance.md)

## Sources

- T. Hastie, A. Montanari, S. Rosset, and R. J. Tibshirani, *Surprises in high-dimensional ridgeless least squares interpolation*, The Annals of Statistics 50(2) (2022), 949–986, Proposition 2 ($\gamma < 1$), Theorem 1 ($\gamma > 1$), and Section 3.2. <https://doi.org/10.1214/21-AOS2133>
