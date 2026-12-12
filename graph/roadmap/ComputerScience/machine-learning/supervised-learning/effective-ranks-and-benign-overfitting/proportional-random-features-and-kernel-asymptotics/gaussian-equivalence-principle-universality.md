# Universality of the Gaussian equivalence principle for random features

Under Hu and Lu's Assumptions (A.1)–(A.8) (including odd smooth activation and noiseless single-index teacher), the optimal regularized empirical objective $\Phi_A(\tau_1, \tau_2) / p$ of nonlinear random features has the same probability limit as its Gaussian equivalent surrogate $\Phi_B(\tau_1, \tau_2) / p$, and under (A.9) their generalization errors coincide.

Consider the proportional-limit random-features model of Hu and Lu (2023) with $n, p, d \to \infty$ ($\eta = p/d$) under Assumptions (A.1)–(A.8): noiseless single-index teacher $y = \theta_{\mathrm{teach}}(\xi^\top g)$ (Assumption (A.3), Equation (5)), convex loss $\ell$ and $\lambda$-strongly convex regularizer $h$ obeying (A.4)–(A.5), and odd smooth activation $\sigma$ obeying (A.6). For regressor matrix $R \in \{A, B\}$ (nonlinear features $A$ vs. Gaussian equivalent $B$ with feature covariance $\Sigma = \mu_1^2 F^\top F + \mu_2^2 I_p$, Equation (12)), define the perturbed empirical objective (Equation (11))

$$
\Phi_R(\tau_1, \tau_2) = \inf_{w \in \mathbb{R}^p} \left\{\sum_{t=1}^n \ell\left(\frac{1}{\sqrt{p}} r_t^\top w; y_t\right) + \sum_{j=1}^p h(w_j) + \tau_1 w^\top \Sigma w + \tau_2 \sqrt{p} \mu_1 \xi^\top F w\right\},
$$

and set $\tau^* = \frac{\lambda / 4}{\mu_1^2 (1 + 2\sqrt{\eta})^2 + \mu_2^2}$ (Equation (13)).

1. **Universality of the empirical objective (Theorem 1, Equations (14)–(16)).** Fix $\tau_1 \in [-\tau^*, \tau^*]$ and $\tau_2 \in [-1, 1]$. For every $\varepsilon \in (0, 1)$, every finite constant $c$, and every $p \ge 1 / \varepsilon^2$,

$$
\mathbb{P}\left(\left|\frac{\Phi_A(\tau_1, \tau_2)}{p} - c\right| \ge 2\varepsilon\right) \le \mathbb{P}\left(\left|\frac{\Phi_B(\tau_1, \tau_2)}{p} - c\right| \ge \varepsilon\right) + \frac{\operatorname{polylog} p}{\varepsilon \sqrt{p}},
$$

and symmetrically with $A$ and $B$ swapped; in particular $\Phi_A(\tau_1, \tau_2)/p \xrightarrow{\mathbb{P}} c$ if and only if $\Phi_B(\tau_1, \tau_2)/p \xrightarrow{\mathbb{P}} c$.
2. **Universality of the generalization error (Proposition 1).** Under additional Assumption (A.9) (existence of the limit $q^*(\tau_1, \tau_2)$ of $\Phi_B(\tau_1, \tau_2)/n$ with partial derivatives $\rho^* = \partial_{\tau_1} q^*(0, 0) \ne 0$ and $\pi^* = \partial_{\tau_2} q^*(0, 0)$), the squared generalization errors satisfy $E_{\mathrm{gen}}(A) \xrightarrow{\mathbb{P}} E_{\mathrm{gen}}^*$ and $E_{\mathrm{gen}}(B) \xrightarrow{\mathbb{P}} E_{\mathrm{gen}}^*$, where $E_{\mathrm{gen}}^* = \mathbb{E}_{z_1, z_2}\bigl[(\theta_{\mathrm{teach}}(z_1) - \theta_{\mathrm{out}}(\pi^* z_1 + \sqrt{\rho^* - (\pi^*)^2} z_2))^2\bigr]$ for independent $z_1, z_2 \sim \mathcal{N}(0, 1)$.

## Depends on

- [Gaussian linearized random-feature model](gaussian-linearized-feature-model.md)
- [Asymptotic spectrum of nonlinear random-feature Gram matrices](asymptotic-spectrum-of-nonlinear-random-feature-gram.md)

## Proof depends on

- [Gaussian linearized random-feature model](gaussian-linearized-feature-model.md)
- [Asymptotic spectrum of nonlinear random-feature Gram matrices](asymptotic-spectrum-of-nonlinear-random-feature-gram.md)

## Expansion

A complete expansion structures the Lindeberg interpolation proof of Hu and Lu (2023):

1. **Sample-by-sample Lindeberg swapping.** Interpolate along $n$ steps replacing one nonlinear feature vector at a time by its Gaussian surrogate while bounding the difference in smooth test functions of $\Phi_A/p$ and $\Phi_B/p$.
2. **Conditional central limit theorem for odd activations.** Prove a quantitative conditional CLT for $(\xi^\top g_k, v^\top z_k)$ using Stein's method and Assumption (A.6) (oddness of $\sigma$) to achieve the $\operatorname{polylog}(p)/\sqrt{p}$ error rate in Theorem 1.
3. **Perturbation differentiation for generalization error (Proposition 1).** Differentiate the limiting free energy $q^*(\tau_1, \tau_2)$ at $(\tau_1, \tau_2) = (0, 0)$ under Assumption (A.9) to transfer convergence in probability to $E_{\mathrm{gen}}(A)$ and $E_{\mathrm{gen}}(B)$.

## Sources

- H. Hu and Y. M. Lu, *Universality laws for high-dimensional learning with random features*, IEEE Transactions on Information Theory 69(3) (2023), 1932–1964, Assumptions (A.1)–(A.9), Theorem 1 (Equations (14)–(16)), and Proposition 1. <https://doi.org/10.1109/TIT.2022.3217698>
- S. Goldt, B. Loureiro, G. Reeves, F. Krzakala, M. Mézard, and L. Zdeborová, *The Gaussian equivalence of generative models for learning with shallow neural networks*, Proceedings of Mathematical and Scientific Machine Learning (MSML 2021), PMLR 145 (2022), 426–471. <https://proceedings.mlr.press/v145/goldt22a.html>
