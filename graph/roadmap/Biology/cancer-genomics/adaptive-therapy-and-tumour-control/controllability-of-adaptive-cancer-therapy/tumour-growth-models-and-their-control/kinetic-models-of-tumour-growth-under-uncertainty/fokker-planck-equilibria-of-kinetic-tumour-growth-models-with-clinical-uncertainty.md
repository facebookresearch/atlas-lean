# Fokker–Planck equilibria of kinetic tumour growth models with clinical uncertainty

**Setting.** A tumour is described by its volume $x > 0$, and all uncertain clinical parameters are collected in a random vector $\mathbf{z}$ with density $\rho(\mathbf{z})$. In one microscopic transition of size $\epsilon$ the volume changes as $x' = x + \Phi^\epsilon_\delta(x/x_L,\mathbf{z})\,x + x\,\eta_\epsilon$, where $x_L(\mathbf{z})$ is a carrying volume, $\eta_\epsilon$ is centred noise with variance $\epsilon\sigma^2$, and the transition function is of order $\epsilon$: for each $\mathbf{z}$, $|\Phi^\epsilon_\delta(x/x_L,\mathbf{z})| \le \epsilon\,g(\mathbf{z},x)$ for all $x > 0$ and some function $g(\mathbf{z},\cdot)$; it satisfies $\Phi^\epsilon_\delta/\epsilon \to \Phi_\delta$ with

$$\Phi_\delta(y,\mathbf{z}) = \frac{\mu}{2\delta}\big(1 - y^\delta\big), \qquad y = x/x_L, \quad \mu = \mu(\mathbf{z}) \in (0,1).$$

The deterministic limit $\dot x = \Phi_\delta(x/x_L)\,x$ is of von Bertalanffy type for $-1 \le \delta < 0$ and Gompertz type as $\delta \to 0$. The volume density $f(\mathbf{z},x,t)$ obeys a Boltzmann-type kinetic equation.

**Proposition (quasi-invariant limit).** Assume that the third absolute moment of the noise is small compared with the transition size, $\langle|\eta_\epsilon|^3\rangle = o(\epsilon)$ as $\epsilon \to 0^+$, and that the density $f$ is such that $\big(x\,g(\mathbf{z},x) + x^2 g(\mathbf{z},x)^2 + x^3 g(\mathbf{z},x)^3 + x^2 + x^3\big) f(\mathbf{z},x,t)$ is integrable in $x$ on $(0,\infty)$. In the time scale $\tau = \epsilon t$, as $\epsilon \to 0^+$ the weak form of the kinetic equation, tested against smooth functions $\varphi$ with bounded derivatives of orders one to three, converges to the weak form of the Fokker–Planck equation with uncertainty

$$\partial_\tau f = \partial_x\Big[-\Phi_\delta(x/x_L,\mathbf{z})\,x\,f + \frac{\sigma^2}{2}\,\partial_x\big(x^2 f\big)\Big],$$

with no-flux boundary condition at $x = 0$.

For each $\mathbf{z}$ it has a unique equilibrium, $f^\infty(\mathbf{z},x) \propto x^{-2}\exp\big(\int^x \frac{2\Phi_\delta(s/x_L)}{\sigma^2 s}\,ds\big)$. With $\gamma = \sigma^2/\mu(\mathbf{z})$:

**Gompertz ($\delta \to 0$).** $f^\infty$ is lognormal,

$$f^\infty(\mathbf{z},x) = \frac{1}{\sqrt{2\pi\gamma}\,x}\exp\Big(-\frac{(\log x - k)^2}{2\gamma}\Big), \qquad k = \log x_L - \gamma.$$

**von Bertalanffy ($-1 \le \delta < 0$).** $f^\infty$ is an Amoroso (generalised inverse gamma) distribution,

$$f^\infty(\mathbf{z},x) = \frac{|\delta|}{\Gamma(k/|\delta|)}\frac{\theta^k}{x^{k+1}}\exp\Big(-\Big(\frac{\theta}{x}\Big)^{|\delta|}\Big), \qquad k = \frac{1}{\gamma|\delta|} + 1, \quad \theta = x_L\Big(\frac{1}{\gamma\delta^2}\Big)^{1/|\delta|},$$

with fat, polynomially decaying tails, i.e. a higher probability of very large tumours.

**Stochastic Galerkin system.** Expanding $f$ in polynomials $\Psi_0,\dots,\Psi_M$ of $\mathbf{z}$ of degree at most $M$, orthonormal for $\rho$, as $f \approx \sum_{k=0}^M \hat f_k(x,\tau)\,\Psi_k(\mathbf{z})$, turns the Fokker–Planck equation into the coupled system

$$\partial_\tau \hat f_k = \partial_x\Big[\sum_{h=0}^M \mathbf{A}_{kh}\hat f_h + D(x)\,\partial_x \hat f_k\Big], \qquad k = 0,\dots,M,$$

where $\mathbf{A}_{kh}(x) = \mathcal{A}_{kh}(x) + \sigma^2 x\,\delta_{kh}$ with $\mathcal{A}_{kh}(x) = -\int x\,\Phi_\delta(x/x_L,\mathbf{z})\,\Psi_k(\mathbf{z})\Psi_h(\mathbf{z})\rho(\mathbf{z})\,d\mathbf{z}$, so that $\mathbf{A}_{kh} = \mathbf{A}_{hk}$, and $D(x) = \sigma^2x^2/2 > 0$ for $x > 0$.

## Remarks

The source requires that $\Phi^\epsilon_\delta$ "is of order $\epsilon$" (v2, Section 2.1), which the domination $|\Phi^\epsilon_\delta| \le \epsilon\,g(\mathbf{z},\cdot)$ above states, at each $\mathbf{z}$: the source works "for any fixed $\mathbf{z}$" (v2, Section 2). It assumes "that the third order moment of $\eta_\epsilon$ is bounded, i.e. $\langle|\eta_\epsilon|^3\rangle < +\infty$", and concludes that the Taylor remainder vanishes as $\epsilon \to 0^+$, from the bound $|R_\varphi(f)| \lesssim \epsilon + \epsilon^2 + \epsilon + \sqrt{\epsilon}$ (v2, Section 2.2); that conclusion presupposes the conditions of the Proposition, that $\langle|\eta_\epsilon|^3\rangle/\epsilon \to 0$ and that the integrals of $f$ in the remainder are finite, which the source leaves implicit.

The source says that the lognormal equilibrium "is characterised by slim tails with exponential decay" (v2, Section 2.2, after equation (13)). Its tail does not decay exponentially: for $X$ with this law, $\mathbb P(X > x) = \mathbb P(\log X > \log x)$ decays like $e^{-(\log x - k)^2/(2\gamma)}$ up to a factor of order $1/\log x$, more slowly than $e^{-cx}$ for every $c > 0$ (derived).

The source prints the Gompertz equilibrium with the exponent $-(\log x - k)/(2\gamma)$, without the square (v2, Section 2.2, after equation (13)), and calls it the lognormal distribution; the lognormal density, stated above, has the exponent $-(\log x - k)^2/(2\gamma)$.

The stochastic Galerkin system is the source's equation (29), written as (30), with $\mathbf{A} = \{\mathcal{A}_{kh} + \sigma^2 x\,\mathbb{I}\}$ and $D(x) = x^2\sigma^2/2$ (v2, Section 5.1); the source's proof of Theorem 5.1 uses "the symmetry of $\mathbf{A}$" and integrates by parts on $(0,\infty)$, and the source assumes the solution "sufficiently regular" (v2, Section 5.1); the vanishing boundary terms and the existence of the integrals are left implicit there.

For this system the source's Theorem 5.1 states: if $\|\partial_x \mathcal{A}_{kh}\|_{L^\infty} \le C_A$ for every $k, h = 0,\dots,M$ and $D(x) > 0$ for every $x > 0$, then $\|\hat{\mathbf{f}}\|_{L^2}^2 \le e^{C_A t}\|\hat{\mathbf{f}}(0)\|_{L^2}^2$ (v2, Section 5.1). Here the solutions of the system are taken regular enough that the integrals $\int_0^\infty \hat f_k^2\,dx$ exist, and such that $\hat f_k\big(\sum_h \mathbf{A}_{kh}\hat f_h + D\,\partial_x \hat f_k\big)$ and $\mathbf{A}_{kh}\hat f_k\hat f_h$ vanish as $x \to 0^+$ and as $x \to \infty$. This bound does not hold in general (derived): take $M = 1$, $z$ uniform on $[-1, 1]$, $\Psi_0 = 1$, $\Psi_1 = \sqrt3\,z$, $\delta \equiv -1$, $\mu(z) = 1/2 + 0.4z \in [0.1, 0.9]$, any constant $x_L$ and $\sigma^2 = 0.1$, so that $D = \sigma^2x^2/2 > 0$. Then $-x\Phi_{-1} = (\mu/2)(x - x_L)$, so $\partial_x\mathcal{A} = \mathbb E[(\mu/2)\Psi\Psi^\top]$ has diagonal entries $0.25$ and off-diagonal entries $0.2/\sqrt3 \approx 0.1155$, and $C_A$ is $0.25$ with the hypothesis on $\mathcal{A}$, or $0.35$ with it on $\mathbf{A}$. For $\hat{\mathbf{f}}(0) = (h, h)$ with $h(x) = \exp\big(-(\log x)^2/4\big)$, for which $\int_0^\infty x^2 h'^2\,dx = \frac12\int_0^\infty h^2\,dx$, the energy identity $\frac{d}{d\tau}\|\hat{\mathbf{f}}\|_{L^2}^2 = \int_0^\infty \hat{\mathbf{f}}\cdot(\partial_x\mathcal{A} + \sigma^2\mathbb{I})\hat{\mathbf{f}}\,dx - \sigma^2\int_0^\infty x^2|\partial_x\hat{\mathbf{f}}|^2\,dx$ gives, at $\tau = 0$, $\frac{d}{d\tau}\|\hat{\mathbf{f}}\|_{L^2}^2 = 0.4155\,\|\hat{\mathbf{f}}\|_{L^2}^2$, which exceeds $0.35\,\|\hat{\mathbf{f}}\|_{L^2}^2$, so the bound fails for small $\tau > 0$.

## Expansion

The Fokker–Planck limit comes from a second-order Taylor expansion of test functions in the weak form, with the third-order remainder vanishing as $\epsilon \to 0$; the drift is the deterministic growth law and the diffusion $\sigma^2x^2/2$ is multiplicative because fluctuations are proportional to size. Setting the no-flux condition to zero gives a first-order ODE whose solution is the stated equilibrium; substituting $\Phi_\delta$ gives $f^\infty \propto x^{1/(\gamma\delta) - 2}\exp\big(-(x/x_L)^\delta/(\gamma\delta^2)\big)$, whose $\delta \to 0$ limit is the lognormal law and whose $\delta < 0$ case is the Amoroso law. The growth law therefore decides the tail of the tumour-size distribution, which matters for predicted risk under uncertainty. Therapy is added as a second transition $x'' = x + \epsilon S(x)u$ with a feedback control minimising $(x'' - x_d)^2 + \nu|u|^p$, which shifts the equilibrium towards a target volume $x_d$.

## Sources

- A. Medaglia, G. Colelli, L. Farina, A. Bacila, P. Bini, E. Marchioni et al., "Uncertainty quantification and control of kinetic models of tumour growth under clinical uncertainties", International Journal of Non-Linear Mechanics 141 (2022), 103933, <https://doi.org/10.1016/j.ijnonlinmec.2022.103933>. Published version of arXiv:2110.05814v2, cited next; locators there, and those marked v2 on this page, refer to that version.
- A. Medaglia, G. Colelli, L. Farina, A. Bacila, P. Bini, E. Marchioni, S. Figini, A. Pichiecchio, M. Zanella, "Uncertainty quantification and control of kinetic models of tumour growth under clinical uncertainties", arXiv:2110.05814v2 (2022), Section 2 (transition scheme, Remark 1, Fokker–Planck limit and its equilibria), Section 3 (therapeutic protocols) and Section 5 (Theorem 5.1), <https://doi.org/10.48550/arXiv.2110.05814>.
