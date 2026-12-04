# Fokker–Planck equilibria of kinetic tumour growth models with clinical uncertainty

**Setting.** A tumour is described by its volume $x > 0$, and all uncertain clinical parameters are collected in a random vector $\mathbf{z}$ with density $\rho(\mathbf{z})$. In one microscopic transition of size $\epsilon$ the volume changes as $x' = x + \Phi^\epsilon_\delta(x/x_L,\mathbf{z})\,x + x\,\eta_\epsilon$, where $x_L(\mathbf{z})$ is a carrying volume, $\eta_\epsilon$ is centred noise with variance $\epsilon\sigma^2$, and the transition function is of order $\epsilon$, $|\Phi^\epsilon_\delta(x/x_L,\mathbf{z})| \le \epsilon\,g(x)$ for $x > 0$ and some function $g$, and satisfies $\Phi^\epsilon_\delta/\epsilon \to \Phi_\delta$ with

$$\Phi_\delta(y,\mathbf{z}) = \frac{\mu}{2\delta}\big(1 - y^\delta\big), \qquad y = x/x_L, \quad \mu = \mu(\mathbf{z}) \in (0,1).$$

The deterministic limit $\dot x = \Phi_\delta(x/x_L)\,x$ is of von Bertalanffy type for $-1 \le \delta < 0$ and Gompertz type as $\delta \to 0$. The volume density $f(\mathbf{z},x,t)$ obeys a Boltzmann-type kinetic equation.

**Proposition (quasi-invariant limit).** Assume that the third absolute moment of the noise is small compared with the transition size, $\langle|\eta_\epsilon|^3\rangle = o(\epsilon)$ as $\epsilon \to 0^+$, and that the density $f$ is such that $\big(x\,g(x) + x^2 g(x)^2 + x^3 g(x)^3 + x^2 + x^3\big) f(\mathbf{z},x,t)$ is integrable in $x$ on $(0,\infty)$. In the time scale $\tau = \epsilon t$, as $\epsilon \to 0^+$ the weak form of the kinetic equation, tested against smooth functions $\varphi$ with bounded derivatives of orders one to three, converges to the weak form of the Fokker–Planck equation with uncertainty

$$\partial_\tau f = \partial_x\Big[-\Phi_\delta(x/x_L,\mathbf{z})\,x\,f + \frac{\sigma^2}{2}\,\partial_x\big(x^2 f\big)\Big],$$

with no-flux boundary condition at $x = 0$.

For each $\mathbf{z}$ it has a unique equilibrium, $f^\infty(\mathbf{z},x) \propto x^{-2}\exp\big(\int^x \frac{2\Phi_\delta(s/x_L)}{\sigma^2 s}\,ds\big)$. With $\gamma = \sigma^2/\mu(\mathbf{z})$:
1. (Gompertz, $\delta \to 0$.) $f^\infty$ is lognormal,

$$f^\infty(\mathbf{z},x) = \frac{1}{\sqrt{2\pi\gamma}\,x}\exp\Big(-\frac{(\log x - k)^2}{2\gamma}\Big), \qquad k = \log x_L - \gamma,$$

The source prints this density as $\frac{1}{\sqrt{2\gamma\pi}\,x}\exp\big(-\frac{(\log x - k)}{2\gamma}\big)$, without the square; the square is restored here, since that is the lognormal law with mean $k$ and variance $\gamma$ of $\log x$ that the $\delta \to 0$ limit of the equilibrium gives.
2. (von Bertalanffy, $-1 \le \delta < 0$.) $f^\infty$ is an Amoroso (generalised inverse gamma) distribution,

$$f^\infty(\mathbf{z},x) = \frac{|\delta|}{\Gamma(k/|\delta|)}\frac{\theta^k}{x^{k+1}}\exp\Big(-\Big(\frac{\theta}{x}\Big)^{|\delta|}\Big), \qquad k = \frac{1}{\gamma|\delta|} + 1, \quad \theta = x_L\Big(\frac{1}{\gamma\delta^2}\Big)^{1/|\delta|},$$

with fat, polynomially decaying tails, i.e. a higher probability of very large tumours.

**Theorem (stochastic Galerkin stability).** Expanding $f$ in polynomials $\Psi_0,\dots,\Psi_M$ of $\mathbf{z}$ of degree at most $M$, orthonormal for $\rho$, gives a coupled system $\partial_\tau \hat f_k = \partial_x\big[\sum_h \mathcal{A}_{kh}\hat f_h + D(x)\,\partial_x \hat f_k\big]$, $k = 0,\dots,M$, with $\mathcal{A}_{kh}(x) = -\int x\,\Phi_\delta(x/x_L,\mathbf{z})\,\Psi_k(\mathbf{z})\Psi_h(\mathbf{z})\rho(\mathbf{z})\,d\mathbf{z}$, so that $\mathcal{A}_{kh} = \mathcal{A}_{hk}$. Assume that the $\hat f_k$ are regular enough that the integrals below exist and that $\hat f_k\big(\sum_h \mathcal{A}_{kh}\hat f_h + D\,\partial_x \hat f_k\big)$ and $\mathcal{A}_{kh}\hat f_k\hat f_h$ vanish as $x \to 0^+$ and as $x \to \infty$. If $\|\partial_x \mathcal{A}_{kh}\|_\infty \le C_A$ for all $k,h \in \{0,\dots,M\}$ and $D > 0$, then $\|\hat{\mathbf{f}}(\tau)\|_{L^2}^2 \le e^{(M+1)C_A\tau}\|\hat{\mathbf{f}}(0)\|_{L^2}^2$ (Theorem 5.1 of the source prints $e^{C_A\tau}$, which drops the factor $M+1$ in bounding $\sum_{k,h=0}^M \int \hat f_k \hat f_h\,\partial_x\mathcal{A}_{kh} \le C_A \int (\sum_{k=0}^M |\hat f_k|)^2 \le (M+1)C_A\|\hat{\mathbf{f}}\|_{L^2}^2$ by Cauchy–Schwarz).

## Remarks

The source requires that $\Phi^\epsilon_\delta$ "is of order $\epsilon$" (Section 2.1), which the domination $|\Phi^\epsilon_\delta| \le \epsilon g$ above states. It assumes "that the third order moment of $\eta_\epsilon$ is bounded, i.e. $\langle|\eta_\epsilon|^3\rangle < +\infty$", and concludes that the Taylor remainder vanishes as $\epsilon \to 0^+$, from the bound $|R_\varphi(f)| \lesssim \epsilon + \epsilon^2 + \epsilon + \sqrt{\epsilon}$ (Section 2.2); that conclusion presupposes the conditions of the Proposition, that $\langle|\eta_\epsilon|^3\rangle/\epsilon \to 0$ and that the integrals of $f$ in the remainder are finite, which the source leaves implicit.

The source says that the lognormal equilibrium "is characterised by slim tails with exponential decay" (Section 2.2, after equation (13)). Its tail does not decay exponentially: for $X$ with this law, $\mathbb P(X > x) = \mathbb P(\log X > \log x)$ decays like $e^{-(\log x)^2/(2\gamma)}$ up to a power of $\log x$, more slowly than $e^{-cx}$ for every $c > 0$ (derived).

The stochastic Galerkin system and $\mathcal{A}_{kh}$ are the source's equation (29); the source's proof of Theorem 5.1 uses "the symmetry of $\mathbf{A}$" and integrates by parts on $(0,\infty)$, and the source assumes the solution "sufficiently regular" (Section 5.1); the vanishing boundary terms and the existence of the integrals are left implicit there.

## Expansion

The Fokker–Planck limit comes from a second-order Taylor expansion of test functions in the weak form, with the third-order remainder vanishing as $\epsilon \to 0$; the drift is the deterministic growth law and the diffusion $\sigma^2x^2/2$ is multiplicative because fluctuations are proportional to size. Setting the no-flux condition to zero gives a first-order ODE whose solution is the stated equilibrium; substituting $\Phi_\delta$ gives $f^\infty \propto x^{1/(\gamma\delta) - 2}\exp\big(-(x/x_L)^\delta/(\gamma\delta^2)\big)$, whose $\delta \to 0$ limit is the lognormal law and whose $\delta < 0$ case is the Amoroso law. The growth law therefore decides the tail of the tumour-size distribution, which matters for predicted risk under uncertainty. Therapy is added as a second transition $x'' = x + \epsilon S(x)u$ with a feedback control minimising $(x'' - x_d)^2 + \nu|u|^p$, which shifts the equilibrium towards a target volume $x_d$.

## Sources

- A. Medaglia, G. Colelli, L. Farina, A. Bacila, P. Bini, E. Marchioni et al., "Uncertainty quantification and control of kinetic models of tumour growth under clinical uncertainties", International Journal of Non-Linear Mechanics 141 (2022), 103933, <https://doi.org/10.1016/j.ijnonlinmec.2022.103933>. Published version of arXiv:2110.05814, cited next; locators there refer to the arXiv version.
- A. Medaglia, G. Colelli, L. Farina, A. Bacila, P. Bini, E. Marchioni, S. Figini, A. Pichiecchio, M. Zanella, "Uncertainty quantification and control of kinetic models of tumour growth under clinical uncertainties", arXiv:2110.05814 (2021), Section 2 (transition scheme, Remark 1, Fokker–Planck limit and its equilibria), Section 3 (therapeutic protocols) and Section 5 (Theorem 5.1), <https://doi.org/10.48550/arXiv.2110.05814>.
