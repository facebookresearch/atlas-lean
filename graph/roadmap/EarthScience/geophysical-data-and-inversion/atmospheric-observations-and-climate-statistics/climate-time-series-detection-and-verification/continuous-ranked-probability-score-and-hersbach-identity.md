# Continuous Ranked Probability Score (CRPS) and Gneiting–Raftery energy identity

For a predictive distribution function $F$ with finite first moment and an outcome $y$, $\mathrm{CRPS}(F, y) = \int (F(x) - \mathbf{1}\{x \ge y\})^2\,dx$ equals $|x_0 - y|$ for a point forecast at $x_0$, satisfies $\mathrm{CRPS}(F, y) = \mathbb{E}|X - y| - \tfrac12\mathbb{E}|X - X'|$, and is strictly proper.

**Setting.** Let $\mathcal{P}_1$ be the set of distribution functions $F$ on $\mathbb{R}$ (nondecreasing, right-continuous, with limits $0$ at $-\infty$ and $1$ at $+\infty$) whose laws have finite first moment. For $F \in \mathcal{P}_1$ and $y \in \mathbb{R}$ define

$$
\mathrm{CRPS}(F, y) = \int_{-\infty}^{\infty} \bigl(F(x) - \mathbf{1}\{x \ge y\}\bigr)^2\,dx ,
$$

where $\mathbf{1}\{x \ge y\}$ is the distribution function of a point mass at $y$. This is a loss: lower is better. Gneiting and Raftery use positively oriented scores, so their CRPS is the negative of this one.

**Theorem.** Let $F \in \mathcal{P}_1$, $y \in \mathbb{R}$, and let $X$, $X'$ be independent with distribution $F$.

**1. Finiteness.** $\mathrm{CRPS}(F, y)$ is finite and nonnegative.

**2. Point forecasts.** If $F = \mathbf{1}\{\cdot \ge x_0\}$, then $\mathrm{CRPS}(F, y) = |x_0 - y|$, the absolute error.

**3. Energy form.**

$$
\mathrm{CRPS}(F, y) = \mathbb{E}|X - y| - \frac12\,\mathbb{E}|X - X'| .
$$

**4. Strict propriety.** For every $G \in \mathcal{P}_1$ and $Y \sim G$,

$$
\mathbb{E}\,\mathrm{CRPS}(F, Y) = \int_{-\infty}^{\infty} G(x)\bigl(1 - G(x)\bigr)\,dx + \int_{-\infty}^{\infty} \bigl(F(x) - G(x)\bigr)^2\,dx ,
$$

so $\mathbb{E}\,\mathrm{CRPS}(F, Y) \ge \mathbb{E}\,\mathrm{CRPS}(G, Y)$, with equality exactly when $F = G$.

**Proof.** (1) The integrand is at most $F(x)$ for $x < y$ and at most $1 - F(x)$ for $x \ge y$, and $\int_{-\infty}^{0} F\,dx + \int_{0}^{\infty} (1 - F)\,dx = \mathbb{E}|X| < \infty$. (2) The integrand is $1$ between $x_0$ and $y$ and $0$ elsewhere. (3) Use $\mathbb{E}|X - y| = \int \bigl(F(x)\mathbf{1}\{x < y\} + (1 - F(x))\mathbf{1}\{x \ge y\}\bigr)dx$ and $\mathbb{E}|X - X'| = 2\int F(x)(1 - F(x))\,dx$; on $x < y$ the difference of integrands is $F - F(1 - F) = F^2$, and on $x \ge y$ it is $(1 - F) - F(1 - F) = (1 - F)^2$. (4) Pointwise, $\mathbb{E}\bigl(F(x) - \mathbf{1}\{Y \le x\}\bigr)^2 = F(x)^2 - 2F(x)G(x) + G(x) = (F(x) - G(x))^2 + G(x)(1 - G(x))$; integrate by Tonelli's theorem. The squared-difference integral vanishes only if $F = G$ almost everywhere, hence everywhere by right-continuity.

**Ensembles.** For an ensemble of $M \ge 1$ members $x_1, \dots, x_M$ with empirical distribution function $F_M$, the energy form gives

$$
\mathrm{CRPS}(F_M, y) = \frac{1}{M}\sum_{i=1}^{M} |x_i - y| - \frac{1}{2M^2}\sum_{i=1}^{M}\sum_{l=1}^{M} |x_i - x_l| .
$$

Hersbach evaluates the same integral piecewise over the $M + 1$ intervals between sorted members, including the two outer intervals $(-\infty, x_{(1)}]$ and $[x_{(M)}, \infty)$, where an outcome outside the ensemble contributes (for the ensemble $\{0\}$ and outcome $1$, the only contribution comes from the scored subinterval $[0, 1]$ of the upper outer interval). His decomposition is of the mean CRPS over a verification sample of cases, not of a single score: averaging the interval contributions over cases, $\overline{\mathrm{CRPS}} = \mathrm{REL} + \mathrm{CRPS}_{\mathrm{pot}}$, and with $\mathrm{UNC} = \frac{1}{N}\sum_{j=1}^{N} \mathrm{CRPS}(F_{\mathrm{clim}}, y_j) = \int F_{\mathrm{clim}}(1 - F_{\mathrm{clim}})\,dx$ for the empirical distribution function $F_{\mathrm{clim}}$ of the $N$ verifying outcomes $y_j$, and $\mathrm{RES} = \mathrm{UNC} - \mathrm{CRPS}_{\mathrm{pot}}$, $\overline{\mathrm{CRPS}} = \mathrm{REL} - \mathrm{RES} + \mathrm{UNC}$ (Hersbach, Section 4).

## Depends on

None.

## Proof depends on

None.

## Sources

- H. Hersbach, Decomposition of the Continuous Ranked Probability Score for Ensemble Prediction Systems, Wea. Forecasting 15 (2000), 559–570, [DOI:10.1175/1520-0434(2000)015<0559:DOTCRP>2.0.CO;2](https://doi.org/10.1175/1520-0434%282000%29015%3C0559:DOTCRP%3E2.0.CO;2)
- T. Gneiting and A. E. Raftery, Strictly Proper Scoring Rules, Prediction, and Estimation, J. Amer. Statist. Assoc. 102 (2007), 359–378, Section 4.2, [DOI:10.1198/016214506000001437](https://doi.org/10.1198/016214506000001437)
