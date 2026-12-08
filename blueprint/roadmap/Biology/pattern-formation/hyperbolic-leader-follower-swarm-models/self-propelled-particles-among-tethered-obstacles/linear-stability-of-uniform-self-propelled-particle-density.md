# Linear stability of a uniform self-propelled particle density among obstacles

Consider the one-dimensional SPP–obstacle macromodel on $\mathbb{R}$ (case a) or on $[0,1]$ with periodic boundary conditions (case b), with a real, even, integrable kernel $\phi$, $\hat\phi_k = \int e^{-ikx}\phi(x)\,dx$, and $\rho_0, \zeta, \eta, \gamma, \mu, \delta > 0$. Let $K = \mathbb{R}$ (case a) or $K = 2\pi\mathbb{Z}$ (case b), $W_\delta(k) = \delta^{-1}(1 - e^{-\delta k^2})\hat\phi_k^2$, $W_0(k) = (k\hat\phi_k)^2$, and $D(k) = \rho_0\gamma^2 k^4\hat\phi_k^2/(\zeta\eta)$ when the obstacle density is closed at second order in $\gamma$, $D \equiv 0$ at first order. Linearize the model around the constant density $\rho_0$, closing the obstacle density by its noisy ($W = W_\delta$) or noiseless ($W = W_0$) approximation. Then $\hat\phi_k$ is real, $D \ge 0$, and:

1. along $\rho e^{ikx + \beta t}$ the first variation of the model is the linearized equation $\partial_t\rho_g + c_1\partial_x\rho_g = \tfrac{\rho_0}{\zeta}\partial_x^2(\mu\rho_g + \phi * \rho_f)$ with $\rho_f = \big(-\tfrac{\gamma}{\eta}c(k) + \tfrac{\gamma^2}{\eta}k^2\hat\phi_k\,\beta\,[\text{second order only}]\big)\rho_g$, where $c(k) = k^2\hat\phi_k$ (noiseless) or $\delta^{-1}(1 - e^{-\delta k^2})\hat\phi_k$ (noisy);
2. for $\rho \ne 0$, $\rho e^{ikx+\beta t}$ solves it exactly when

    $$\beta = \alpha(k) = \frac{-ikc_1 + \tfrac{\rho_0}{\zeta}k^2\big(\tfrac{\gamma}{\eta}W(k) - \mu\big)}{1 + D(k)},$$

    and $\alpha(0) = 0$;
3. $W_\delta$ attains a maximum $m_\delta$ on $K$, and the constant state is linearly stable (every solving mode with $k \in K$, $k \ne 0$, has $\operatorname{Re}\alpha < 0$) iff $m_\delta < \mu\eta/\gamma$; if $m_\delta = \mu\eta/\gamma$, some $k \in K$, $k \ne 0$, has a neutral mode; the same holds for $W_0$ whenever it attains a maximum $m_0$ on $K$; the criterion is the same at both orders;
4. $\delta^{-1}(1 - e^{-\delta k^2}) \le k^2$, so $W_\delta \le W_0$, and stability without noise implies stability with noise; as $\delta \downarrow 0$, $W_\delta(k) \to W_0(k)$ and $\alpha(k)$ tends to its noiseless value; $\sup_K W_\delta \to \sup_K W_0$ if the latter is finite, and $\sup_K W_\delta \to \infty$ otherwise; at first order without noise, $\operatorname{Re}\alpha(k) = \tfrac{\rho_0 k^2}{\zeta}\big(\tfrac{\gamma}{\eta}(k\hat\phi_k)^2 - \mu\big)$.

## Remarks

The source's claims beyond the statement above. Section "Linear Stability Analysis", Interpretation after Corollary 2: "We see that SPP self-repulsion, strong obstacle springs and high obstacle friction stabilise the system." "In case of purely local interactions, $\hat\phi_k$ is constant and we see that the we have destabilisation for all parameter values, since for large frequencies the real part of $\alpha$ will always become positive." Example 1, for $\phi(x) = C\frac{3}{2r_I}\big(1 - \frac{|x|}{r_I}\big)^2$ if $|x| < r_I$ and $0$ else: "we can calculate the Fourier coefficients explicitly and obtain $\hat\phi_k = 6C\frac{r_I k - \sin(r_I k)}{(r_I k)^3}$. The function $F(k) = (k\hat\phi_k)^2$ … attains its maximum at $k = \pi/r_I$ and we hence find that if $\big(\frac{6C}{\pi r_I}\big)^2 < \frac{\mu\eta}{\gamma}$ then the spatially constant steady state is linearly stable." (displays set inline)

## Expansion

Fourier transform the linearized equation $\partial_t\rho_g + c_1\partial_x\rho_g = \tfrac{\rho_0}{\zeta}\partial_x^2(\mu\rho_g + \phi * \rho_f)$, using $\widehat{M_{2\delta}} = e^{-\delta k^2}$. Substituting the second-order obstacle density, whose $\partial_t$ term moves to the left-hand side and produces the factor $1 + D(k)$, gives $\partial_t\hat\rho_g = \alpha(k)\hat\rho_g$. The denominator is positive, so stability is decided by the real part of the numerator. The order-$\gamma^2$ correction changes growth and decay rates but not the stability threshold.

Statement prerequisites:

- [Quasi-static obstacle density under strong tethers](quasi-static-obstacle-density-under-strong-tethers.md)

## Sources

- Aceves-Sanchez P, Degond P, Keaveny EE, Manhart A, Merino-Aceituno S, Peurichard D. Large-scale dynamics of self-propelled particles moving through obstacles: model derivation and pattern formation. *Bulletin of Mathematical Biology* 82 (2020) 129. <https://doi.org/10.1007/s11538-020-00805-z>. PMCID: PMC7519010.
