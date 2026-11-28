# Eigenvalue-ratio limitation of Allee-type cancer models

**Setting.** Let $x(t) \ge 0$ be the number of cancer cells. Richards' model $\dot x = \nu r x\bigl(1 - (x/K)^{1/\nu}\bigr)$, with $r > 0$ and shape parameter $\nu > 0$, has an unstable extinction state with growth rate $\lambda_{\mathrm{grow}} = \nu r$ and a stable carrying capacity $K$ with saturation rate $-\lambda_{\mathrm{sat}} = r$, so $|\lambda_{\mathrm{grow}}/\lambda_{\mathrm{sat}}| = \nu$; typical cancer progression (fast early growth, slower saturation) requires $|\lambda_{\mathrm{grow}}/\lambda_{\mathrm{sat}}| \ge 1$, i.e. $\nu \ge 1$ ($\nu = 1$ logistic, $\nu \to \infty$ Gompertz). To represent immune control, the generalized Allee model

$$\dot x = -\nu^2 r\, x\Bigl(1 - \bigl(\tfrac{x}{A}\bigr)^{1/\nu}\Bigr)\Bigl(1 - \bigl(\tfrac{x}{K}\bigr)^{1/\nu}\Bigr), \qquad 0 < A < K,$$

adds an extinction threshold $A$ (the immune response): $x = 0$ and $x = K$ are stable and $x = A$ is unstable.

**Proposition.** In the generalized Allee model the linearisation rates are

$$\lambda_A = \nu r\bigl(1 - (A/K)^{1/\nu}\bigr) > 0, \qquad \lambda_K = -\nu r\bigl((K/A)^{1/\nu} - 1\bigr) < 0,$$

so the ratio of growth just above the threshold to saturation near $K$ is

$$\Bigl|\frac{\lambda_A}{\lambda_K}\Bigr| = \Bigl(\frac{A}{K}\Bigr)^{1/\nu} < 1$$

for every shape parameter $\nu > 0$: in this model, growth just above the threshold is slower than saturation near $K$, so it cannot reproduce the fast-escape, slow-saturation shape of observed cancer progression.

## Expansion

The formulas follow by differentiating the right-hand side at $x = A$ and $x = K$: only the factor that vanishes contributes, with derivative $-1/(\nu A)$ or $-1/(\nu K)$ respectively, and the ratio simplifies because $(1 - a)/(a^{-1} - 1) = a$ for $a = (A/K)^{1/\nu}$. The source does not conclude that every fixed threshold fails. Its Model 2 adds to Richards' model an immune term $-s(t)$ that removes a number of cells per unit time; for a suitable constant $s$ it has an extinction threshold $0 < A < K$, and its ratio is at least $1$ for every $\nu \ge 1$. With random stem-cell mutations at a rate that increases with age, the model reproduces the typical age-specific cumulative risk of most cancers with a constant immune response, and an immune response $s(t)$ that varies in time reproduces the unusual cumulative risk of breast cancer in women. Carcinogenesis is then a noise-induced tipping point: random mutations carry the number of mutated cells across the extinction threshold.

## Sources

- F. Bastian, H. Alkhayuon, K. Mulchrone, M. O'Riordain, S. M. Wieczorek, "Cancer model with moving extinction threshold reproduces real cancer data", *Journal of The Royal Society Interface* 22(231) (2025), 20240844, Richards' model and the generalized Allee model (Model 1) with their linear stability analysis, Model 2 and the Conclusions, <https://doi.org/10.1098/rsif.2024.0844> (preprint arXiv:2506.05992).
