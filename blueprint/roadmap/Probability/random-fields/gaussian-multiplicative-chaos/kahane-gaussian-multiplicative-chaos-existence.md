# Kahane's theorem on subcritical Gaussian multiplicative chaos

For a log-correlated Gaussian field on $D \subset \mathbb{R}^d$ with mollification $h_\varepsilon$, the renormalized exponential measures $M_{\gamma, \varepsilon}$ converge to a nondegenerate Radon measure if and only if $0 \le \gamma < \sqrt{2d}$.

Let $d \ge 1$, let $D \subset \mathbb{R}^d$ be a bounded domain, and let $h$ be a log-correlated Gaussian field on $D$ with standard mollified or sphere-average (circle-average when $d = 2$) regularizations $h_\varepsilon$ ($\varepsilon > 0$). For $\gamma \ge 0$, define the approximating random measures

$$
M_{\gamma, \varepsilon}(dx) := \exp\left(\gamma h_\varepsilon(x) - \frac{\gamma^2}{2}\operatorname{Var}\bigl(h_\varepsilon(x)\bigr)\right)\, dx.
$$

Then:

1. **Subcritical regime ($0 \le \gamma < \sqrt{2d}$; for the 2D GFF, $0 \le \gamma < 2$):** as $\varepsilon \downarrow 0$, $M_{\gamma, \varepsilon}$ converges in probability (and in $L^1$ for every compact $K \subset D$) in the weak topology of Radon measures on $D$ to a nontrivial, almost surely atomless, strictly positive random Radon measure $M_\gamma$, independent of the choice of standard mollifier.

2. **Supercritical and critical degeneracy ($\gamma \ge \sqrt{2d}$):** the unadjusted limit $M_{\gamma, \varepsilon} \to 0$ weakly in probability (at $\gamma = \sqrt{2d}$, a nontrivial critical measure requires additional Seneta–Heyde or derivative renormalization).

## Depends on

- [Log-correlated Gaussian field and circle-average regularization](log-correlated-gaussian-field-and-circle-average.md)

## Proof depends on

- [Log-correlated Gaussian field and circle-average regularization](log-correlated-gaussian-field-and-circle-average.md)

## Sources

- J.-P. Kahane, *Sur le chaos multiplicatif*, Ann. Sci. Math. Québec 9 (1985), 105–150.
- N. Berestycki, *An elementary approach to Gaussian multiplicative chaos*, Electron. Commun. Probab. 22 (2017), no. 27, 1–12, Theorem 1.1, [Project Euclid](https://doi.org/10.1214/17-ECP58).
- R. Rhodes and V. Vargas, *Gaussian multiplicative chaos and applications: a review*, Probab. Surv. 11 (2014), 315–392, [Project Euclid](https://doi.org/10.1214/13-PS218), Section 2, Theorem 2.1 and Section 3.
