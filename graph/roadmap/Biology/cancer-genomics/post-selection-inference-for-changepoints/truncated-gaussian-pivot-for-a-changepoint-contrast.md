# Truncated-Gaussian pivot for testing a selected changepoint

Let $\theta \in \mathbb{R}^n$ and $\sigma > 0$, and let $Y = \theta + \varepsilon$ with $\varepsilon \sim \mathcal{N}_n(0, \sigma^2 I_n)$ (the **saturated model**). A selection procedure maps each data vector $y$ to a record $M(y)$; fix a record $M_0$, and let the matrix $\Gamma$ and the contrast $v \in \mathbb{R}^n \setminus \{0\}$ be determined by $M_0$ only. Suppose the selection event $E = \{y : M(y) = M_0\}$ is measurable, has positive probability, and differs from the closed cone $\{y : \Gamma y \ge 0\}$ by a Lebesgue-null set. Let $\Pi_v^{\perp}$ be the orthogonal projection onto $v^{\perp}$.

Put $\rho = \Gamma v / \|v\|_2^2$, $\tau = \sigma \|v\|_2$, and, for each data vector $y$,

$$\mathcal{V}^{\mathrm{lo}}(y) = v^{\top} y - \min_{j : \rho_j > 0} \frac{(\Gamma y)_j}{\rho_j}, \qquad \mathcal{V}^{\mathrm{up}}(y) = v^{\top} y - \max_{j : \rho_j < 0} \frac{(\Gamma y)_j}{\rho_j},$$

with the conventions $\min \emptyset = +\infty$, $\max \emptyset = -\infty$; $\Phi$ is the standard Gaussian distribution function, with $\Phi(-\infty) = 0$ and $\Phi(+\infty) = 1$.

**Theorem (polyhedral lemma; Lee et al. 2016, Tibshirani et al. 2016, as used by Hyun et al. 2021, Eqs. 5, 8 and 9 of the published edition).** Let $P_E$ be the law of $Y$ conditioned on $E$. For $P_E$-almost every $y$, the interval $I(y) = [\mathcal{V}^{\mathrm{lo}}(y), \mathcal{V}^{\mathrm{up}}(y)]$ has positive $\mathcal{N}(v^{\top}\theta, \tau^2)$ probability, $\Phi(\mathcal{V}^{\mathrm{up}}(y)/\tau) - \Phi(\mathcal{V}^{\mathrm{lo}}(y)/\tau) > 0$, and the regular conditional law of $v^{\top} Y$ given $\Pi_v^{\perp} Y$ under $P_E$, at $\Pi_v^{\perp} y$, is $\mathcal{N}(v^{\top}\theta, \tau^2)$ conditioned on $I(y)$. If moreover $v^{\top}\theta = 0$, then

$$p(y) = \frac{\Phi(\mathcal{V}^{\mathrm{up}}(y)/\tau) - \Phi(v^{\top} y/\tau)}{\Phi(\mathcal{V}^{\mathrm{up}}(y)/\tau) - \Phi(\mathcal{V}^{\mathrm{lo}}(y)/\tau)}$$

(with $x / 0 = 0$) is uniform on $[0, 1]$ under $P_E$, and $P_E(p \le \alpha) = \alpha$ for every $\alpha \in [0, 1]$: the one-sided test of $H_0 : v^{\top}\theta = 0$ that rejects when $p \le \alpha$ has conditional type I error exactly $\alpha$.

## Expansion

Decompose $y = \Pi_v^{\perp} y + (v^{\top} y)\, v / \|v\|_2^2$. Then $\Gamma y = \Gamma \Pi_v^{\perp} y + \rho\, (v^{\top} y) \ge 0$. Holding $z = \Pi_v^{\perp} y = \Pi_v^{\perp} y_{\mathrm{obs}}$ fixed, each row with $\rho_j > 0$ gives a lower bound and each row with $\rho_j < 0$ an upper bound on $v^{\top} y$; using $(\Gamma z)_j = (\Gamma y_{\mathrm{obs}})_j - \rho_j v^{\top} y_{\mathrm{obs}}$ these bounds are exactly $\mathcal{V}^{\mathrm{lo}}$ and $\mathcal{V}^{\mathrm{up}}$ (rows with $\rho_j = 0$ do not involve $v^{\top} y$). The null set by which the selection event may differ from the cone has conditional probability zero, so it does not change the conditional law. For Gaussian $Y$, $v^{\top} Y$ is independent of $\Pi_v^{\perp} Y$, so conditioning only truncates its $\mathcal{N}(v^{\top}\theta, \tau^2)$ law. The probability integral transform of a truncated normal is uniform, which yields the pivot.

Statement prerequisites:

- [Binary segmentation selects a polyhedral cone of data vectors](polyhedral-selection-event-of-binary-segmentation.md)

## Sources

- S. Hyun, K. Z. Lin, M. G'Sell and R. J. Tibshirani, "Post-selection inference for changepoint detection algorithms with application to copy number variation data", Biometrics 77 (2021), 1037–1049, <https://doi.org/10.1111/biom.13422>. Numbering of the published journal edition: Section 2.1.1 (CUSUM statistic, Eq. 3), Section 2.2.1 (saturated-model selective distribution, Eq. 5), Section 3.1.2 (Proposition 2, the wild binary segmentation record) and Section 3.2.1 (truncated-Gaussian pivot and truncation limits, Eqs. 8–9).
- J. D. Lee, D. L. Sun, Y. Sun and J. E. Taylor, "Exact post-selection inference, with application to the lasso", Annals of Statistics 44 (2016), 907–927, <https://doi.org/10.1214/15-AOS1371>.
