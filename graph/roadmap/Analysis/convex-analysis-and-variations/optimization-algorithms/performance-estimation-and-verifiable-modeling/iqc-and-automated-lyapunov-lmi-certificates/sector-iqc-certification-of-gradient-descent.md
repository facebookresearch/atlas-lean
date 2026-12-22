# Analytic sector-IQC certification of fixed-step gradient descent

Solving the $2 \times 2$ sector-IQC dissipation LMI for fixed-step gradient descent with $P = 1$ yields a closed-form certificate proving exact linear convergence at rate $\rho = \max(|1 - hL|, |1 - h\mu|)$ for every $0 < h < 2/L$ on $\mathcal{F}_{\mu, L}(\mathbb{R}^d)$.

Let $0 < \mu < L < \infty$ and $0 < h < 2/L$. For gradient descent ($A = 1$, $B = -h$, $C = 1$, $D = 0$) paired with the pointwise sector IQC multiplier $M_{\text{sec}} = \begin{pmatrix} -\mu L & (L + \mu)/2 \\ (L + \mu)/2 & -1 \end{pmatrix}$ and storage scalar $P = 1$, the dissipation LMI is

$$
\mathcal{M}(\rho, \lambda) := \begin{pmatrix} 1 - \rho^2 - \lambda \mu L & -h + \frac{\lambda(L + \mu)}{2} \\ -h + \frac{\lambda(L + \mu)}{2} & h^2 - \lambda \end{pmatrix} \preceq 0.
$$

Set $\rho := \max(|1 - hL|, |1 - h\mu|) \in (0, 1)$.

- If $0 < h \le \frac{2}{L + \mu}$ (so $\rho = 1 - h\mu$), choosing $\lambda := \frac{2h(1 - h\mu)}{L - \mu} > 0$ gives $h^2 - \lambda = -\frac{h(2 - h(L + \mu))}{L - \mu} \le 0$ and $\det \mathcal{M}(\rho, \lambda) = 0$, certifying $\mathcal{M}(\rho, \lambda) \preceq 0$.
- If $\frac{2}{L + \mu} \le h < \frac{2}{L}$ (so $\rho = hL - 1$), choosing $\lambda := \frac{2h(hL - 1)}{L - \mu} > 0$ gives $h^2 - \lambda = -\frac{h(h(L + \mu) - 2)}{L - \mu} \le 0$ and $\det \mathcal{M}(\rho, \lambda) = 0$, again certifying $\mathcal{M}(\rho, \lambda) \preceq 0$.

By the dissipation LMI theorem with $P = 1$ ($\kappa(P) = 1$), this certifies $\|x_k - x_\star\| \le \max(|1 - hL|, |1 - h\mu|)^k \|x_0 - x_\star\|$ for all $k \ge 0$, demonstrating that even the simplest memoryless sector IQC recovers the tight PEP contraction rate of gradient descent.

## Depends on

- [Canonical Lur'e state-space realizations of GD, Heavy-Ball, and Nesterov AGD](lure-realizations-of-gd-heavy-ball-and-nesterov.md)
- [Pointwise sector IQC for smooth strongly convex gradients](sector-iqc-for-strongly-convex-smooth-gradients.md)
- [Dissipation LMI certifying linear convergence via hard IQCs](iqc-dissipation-inequality-lmi-for-exponential-convergence.md)

## Proof depends on

- [Pointwise sector IQC for smooth strongly convex gradients](sector-iqc-for-strongly-convex-smooth-gradients.md)
- [Dissipation LMI certifying linear convergence via hard IQCs](iqc-dissipation-inequality-lmi-for-exponential-convergence.md)

## Sources

- L. Lessard, B. Recht, and A. Packard, "Analysis and design of optimization algorithms via integral quadratic constraints," *SIAM Journal on Optimization* 26(1):57–95, 2016, Section 4.4, [doi:10.1137/15M1009597](https://doi.org/10.1137/15M1009597).
