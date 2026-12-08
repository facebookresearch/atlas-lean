# Exact $L^2$ threshold $\gamma < \sqrt{2}$ versus critical threshold $\gamma_c = 2$ for 2D GMC

For two-dimensional subcritical Gaussian multiplicative chaos $M_\gamma(dx) = \lim_{\varepsilon \downarrow 0} \varepsilon^{\gamma^2/2} e^{\gamma h_\varepsilon(x)}\,dx$ ($\gamma \in [0, 2)$), $\mathbb{E}[M_\gamma(U)^2] < \infty$ holds if and only if $\gamma^2 < d = 2$ ($\gamma < \sqrt{2}$), whereas non-degeneracy and $L^1$ convergence persist up to $\gamma_c = 2$.

Let $D \subsetneq \mathbb{C}$ be a bounded simply connected planar domain ($d = 2$), let $h$ be the continuum zero-boundary Gaussian free field on $D$ with circle-average regularization $h_\varepsilon(x)$ (satisfying $\operatorname{Var}(h_\varepsilon(x)) = \log(1/\varepsilon) + \log\operatorname{CR}(x; D)$ and $\operatorname{Cov}(h_\varepsilon(x), h_\varepsilon(y)) = \log\frac{1}{|x - y| \vee \varepsilon} + O_U(1)$ uniformly on compact subsets $U \Subset D$), and define for $\gamma \ge 0$ and small $\varepsilon > 0$

$$
M_{\gamma, \varepsilon}(dx) := \varepsilon^{\gamma^2/2} e^{\gamma h_\varepsilon(x)}\, dx = \operatorname{CR}(x; D)^{\gamma^2/2} \exp\!\left(\gamma h_\varepsilon(x) - \frac{\gamma^2}{2}\operatorname{Var}\bigl(h_\varepsilon(x)\bigr)\right) dx.
$$

Let $U \Subset D$ be any nonempty bounded open subset compactly contained in $D$.

1. **Exact Gaussian second-moment evaluation and uniform $L^2$ threshold:** By Tonelli's theorem and the Gaussian moment-generating identity $\mathbb{E}[\exp(\gamma(h_\varepsilon(x) + h_\varepsilon(y)) - \frac{\gamma^2}{2}(\operatorname{Var}(h_\varepsilon(x)) + \operatorname{Var}(h_\varepsilon(y))))] = \exp(\gamma^2 \operatorname{Cov}(h_\varepsilon(x), h_\varepsilon(y)))$, there exist constants $0 < c_U \le C_U < \infty$ (depending only on $U, D, \gamma$) such that for all sufficiently small $\varepsilon > 0$,

$$
c_U \iint_{U \times U} (|x - y| \vee \varepsilon)^{-\gamma^2}\, dx\, dy \le \mathbb{E}\!\left[M_{\gamma, \varepsilon}(U)^2\right] \le C_U \iint_{U \times U} (|x - y| \vee \varepsilon)^{-\gamma^2}\, dx\, dy.
$$

Passing to planar polar coordinates $r = |x - y|$ around $x \in U$, the radial integral $\int_0^R (r \vee \varepsilon)^{-\gamma^2}\, 2\pi r\, dr$ equals $\pi \varepsilon^{2 - \gamma^2} + \frac{2\pi}{2 - \gamma^2}(R^{2 - \gamma^2} - \varepsilon^{2 - \gamma^2})$ for $\gamma^2 \ne 2$, and $\pi + 2\pi \log(R/\varepsilon)$ at $\gamma^2 = 2$. Therefore, for all $\gamma \ge 0$,

$$
\sup_{\varepsilon > 0} \mathbb{E}\!\left[M_{\gamma, \varepsilon}(U)^2\right] < \infty \iff \gamma^2 < 2 \quad (\text{i.e. } 0 \le \gamma < \sqrt{2}).
$$

For $0 \le \gamma < \sqrt{2}$, $M_{\gamma, \varepsilon}(U)$ converges in $L^2$ to $M_\gamma(U)$ as $\varepsilon \downarrow 0$, so $\mathbb{E}[M_\gamma(U)^2] < \infty$.

2. **Strict gap between the $L^2$ threshold and the critical threshold $\gamma_c = 2$:** Throughout the subcritical regime $\gamma \in [0, 2)$, the limiting measure $M_\gamma$ is nontrivial and satisfies (via the exact GMC moment threshold $q < 2d/\gamma^2 = 4/\gamma^2$)

$$
\mathbb{E}\!\left[M_\gamma(U)^2\right] < \infty \iff \gamma^2 < 2 \quad (\text{for } \gamma \in [0, 2)).
$$

In particular, for $\sqrt{2} \le \gamma < 2$, the second moment $\mathbb{E}[M_\gamma(U)^2] = \infty$ diverges (and $\mathbb{E}[M_{\gamma, \varepsilon}(U)^2]$ diverges logarithmically at $\gamma = \sqrt{2}$ and as $\varepsilon^{2 - \gamma^2}$ for $\gamma > \sqrt{2}$), yet $M_{\gamma, \varepsilon}(U)$ still converges in $L^1$ to a strictly positive, non-degenerate random measure $M_\gamma$, whereas degeneracy $M_{\gamma, \varepsilon} \to 0$ sets in only at $\gamma \ge \gamma_c = \sqrt{2d} = 2$ (where $M_\gamma \equiv 0$ trivially has zero variance).

## Depends on

- [Log-correlated Gaussian field](log-correlated-gaussian-field.md)
- [Circle averages of the planar GFF](circle-average-process-of-the-gff.md)
- [Kahane's theorem on subcritical Gaussian multiplicative chaos](kahane-gaussian-multiplicative-chaos-existence.md)
- [Moments of Gaussian multiplicative chaos](gmc-moments.md)

## Proof depends on

- [Log-correlated Gaussian field](log-correlated-gaussian-field.md)
- [Circle averages of the planar GFF](circle-average-process-of-the-gff.md)
- [Kahane's theorem on subcritical Gaussian multiplicative chaos](kahane-gaussian-multiplicative-chaos-existence.md)
- [Kahane's convexity inequality for Gaussian multiplicative chaos](kahane-convexity-inequality.md)
- [Moments of Gaussian multiplicative chaos](gmc-moments.md)

## Sources

- J.-P. Kahane, *Sur le chaos multiplicatif*, Ann. Sci. Math. Québec 9 (1985), 105–150, Section 3.
- N. Berestycki, *An elementary approach to Gaussian multiplicative chaos*, Electron. Commun. Probab. 22 (2017), no. 27, 1–12, [Project Euclid](https://doi.org/10.1214/17-ECP58), Sections 2–3.
- R. Rhodes and V. Vargas, *Gaussian multiplicative chaos and applications: a review*, Probab. Surv. 11 (2014), 315–392, [Project Euclid](https://doi.org/10.1214/13-PS218), Section 2, Theorems 2.3 and 2.11.
- N. Berestycki and E. Powell, *Gaussian Free Field and Liouville Quantum Gravity*, Cambridge Univ. Press (2025), [Cambridge University Press](https://doi.org/10.1017/9781009405492), Chapter 3.
