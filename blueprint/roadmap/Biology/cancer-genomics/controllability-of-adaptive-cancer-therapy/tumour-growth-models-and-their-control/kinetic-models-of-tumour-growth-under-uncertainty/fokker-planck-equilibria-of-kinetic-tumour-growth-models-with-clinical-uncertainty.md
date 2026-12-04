# Fokker–Planck equilibria of kinetic tumour growth models with clinical uncertainty

**Setting.** A tumour is described by its volume $x > 0$, and all uncertain clinical parameters are collected in a random vector $\mathbf{z}$ with density $\rho(\mathbf{z})$. In one microscopic transition of size $\epsilon$ the volume changes as $x' = x + \Phi^\epsilon_\delta(x/x_L,\mathbf{z})\,x + x\,\eta_\epsilon$, where $x_L(\mathbf{z})$ is a carrying volume, $\eta_\epsilon$ is centred noise with variance $\epsilon\sigma^2$, and the transition function satisfies $\Phi^\epsilon_\delta/\epsilon \to \Phi_\delta$ with

$$\Phi_\delta(y,\mathbf{z}) = \frac{\mu}{2\delta}\big(1 - y^\delta\big), \qquad y = x/x_L, \quad \mu = \mu(\mathbf{z}) \in (0,1).$$

The deterministic limit $\dot x = \Phi_\delta(x/x_L)\,x$ is of von Bertalanffy type for $-1 \le \delta < 0$ and Gompertz type as $\delta \to 0$. The volume density $f(\mathbf{z},x,t)$ obeys a Boltzmann-type kinetic equation.

**Proposition (quasi-invariant limit).** Assume that the third absolute moment of the noise is small compared with the transition size, $\langle|\eta_\epsilon|^3\rangle = o(\epsilon)$ as $\epsilon \to 0^+$ (for example $\eta_\epsilon = \sqrt\epsilon\,\sigma\eta$ with a fixed centred $\eta$ of unit variance and $\langle|\eta|^3\rangle < \infty$, so that $\langle|\eta_\epsilon|^3\rangle = O(\epsilon^{3/2})$). In the time scale $\tau = \epsilon t$, as $\epsilon \to 0^+$ the weak form of the kinetic equation, tested against smooth functions $\varphi$, converges to the weak form of the Fokker–Planck equation with uncertainty

$$\partial_\tau f = \partial_x\Big[-\Phi_\delta(x/x_L,\mathbf{z})\,x\,f + \frac{\sigma^2}{2}\,\partial_x\big(x^2 f\big)\Big],$$

with no-flux boundary condition at $x = 0$.

The source (Section 2) assumes "that the third order moment of $\eta_\epsilon$ is bounded, i.e. $\langle|\eta_\epsilon|^3\rangle < +\infty$", and from it bounds the Taylor remainder by $|R_\varphi(f)| \lesssim \epsilon + \epsilon^2 + \sqrt\epsilon + \epsilon$; that bound needs the third-order term $\frac1\epsilon\langle|\Phi^\epsilon_\delta x + x\eta_\epsilon|^3\rangle$ to vanish, which holds under $\langle|\eta_\epsilon|^3\rangle = o(\epsilon)$ but not under finiteness alone. For instance, $\eta_\epsilon = \pm A$ with probability $\epsilon\sigma^2/(2A^2)$ each (and $0$ otherwise), for a fixed $A \in (0,1)$, has mean $0$, variance $\epsilon\sigma^2$ and finite third moment $\epsilon\sigma^2A$, yet the rescaled collision term converges to the jump operator $\frac{\sigma^2}{2A^2}\big[\varphi(x(1+A)) + \varphi(x(1-A)) - 2\varphi(x)\big]$ rather than to the diffusion term; the page therefore states the condition $\langle|\eta_\epsilon|^3\rangle = o(\epsilon)$.

For each $\mathbf{z}$ it has a unique equilibrium, $f^\infty(\mathbf{z},x) \propto x^{-2}\exp\big(\int^x \frac{2\Phi_\delta(s/x_L)}{\sigma^2 s}\,ds\big)$. With $\gamma = \sigma^2/\mu(\mathbf{z})$:
1. (Gompertz, $\delta \to 0$.) $f^\infty$ is lognormal,

$$f^\infty(\mathbf{z},x) = \frac{1}{\sqrt{2\pi\gamma}\,x}\exp\Big(-\frac{(\log x - k)^2}{2\gamma}\Big), \qquad k = \log x_L - \gamma,$$

with thin, exponentially decaying tails. The source prints this density as $\frac{1}{\sqrt{2\gamma\pi}\,x}\exp\big(-\frac{(\log x - k)}{2\gamma}\big)$, without the square; the square is restored here, since that is the lognormal law with mean $k$ and variance $\gamma$ of $\log x$ that the $\delta \to 0$ limit of the equilibrium gives.
2. (von Bertalanffy, $-1 \le \delta < 0$.) $f^\infty$ is an Amoroso (generalised inverse gamma) distribution,

$$f^\infty(\mathbf{z},x) = \frac{|\delta|}{\Gamma(k/|\delta|)}\frac{\theta^k}{x^{k+1}}\exp\Big(-\Big(\frac{\theta}{x}\Big)^{|\delta|}\Big), \qquad k = \frac{1}{\gamma|\delta|} + 1, \quad \theta = x_L\Big(\frac{1}{\gamma\delta^2}\Big)^{1/|\delta|},$$

with fat, polynomially decaying tails, i.e. a higher probability of very large tumours.

**Theorem (stochastic Galerkin stability).** Expanding $f$ in orthogonal polynomials of $\mathbf{z}$ up to degree $M$ gives a coupled system $\partial_\tau \hat f_k = \partial_x\big[\sum_h \mathcal{A}_{kh}\hat f_h + D(x)\,\partial_x \hat f_k\big]$. If $\|\partial_x \mathcal{A}_{kh}\|_\infty \le C_A$ for all $k,h \in \{0,\dots,M\}$ and $D > 0$, then $\|\hat{\mathbf{f}}(\tau)\|_{L^2}^2 \le e^{(M+1)C_A\tau}\|\hat{\mathbf{f}}(0)\|_{L^2}^2$ (Theorem 5.1 of the source prints $e^{C_A\tau}$, which drops the factor $M+1$ in bounding $\sum_{k,h=0}^M \int \hat f_k \hat f_h\,\partial_x\mathcal{A}_{kh} \le C_A \int (\sum_{k=0}^M |\hat f_k|)^2 \le (M+1)C_A\|\hat{\mathbf{f}}\|_{L^2}^2$ by Cauchy–Schwarz).

## Expansion

The Fokker–Planck limit comes from a second-order Taylor expansion of test functions in the weak form, with the third-order remainder vanishing as $\epsilon \to 0$; the drift is the deterministic growth law and the diffusion $\sigma^2x^2/2$ is multiplicative because fluctuations are proportional to size. Setting the no-flux condition to zero gives a first-order ODE whose solution is the stated equilibrium; substituting $\Phi_\delta$ gives $f^\infty \propto x^{1/(\gamma\delta) - 2}\exp\big(-(x/x_L)^\delta/(\gamma\delta^2)\big)$, whose $\delta \to 0$ limit is the lognormal law and whose $\delta < 0$ case is the Amoroso law. The growth law therefore decides the tail of the tumour-size distribution, which matters for predicted risk under uncertainty. Therapy is added as a second transition $x'' = x + \epsilon S(x)u$ with a feedback control minimising $(x'' - x_d)^2 + \nu|u|^p$, which shifts the equilibrium towards a target volume $x_d$.

## Sources

- A. Medaglia, G. Colelli, L. Farina, A. Bacila, P. Bini, E. Marchioni et al., "Uncertainty quantification and control of kinetic models of tumour growth under clinical uncertainties", International Journal of Non-Linear Mechanics 141 (2022), 103933, <https://doi.org/10.1016/j.ijnonlinmec.2022.103933>. Published version of arXiv:2110.05814, cited next; locators there refer to the arXiv version.
- A. Medaglia, G. Colelli, L. Farina, A. Bacila, P. Bini, E. Marchioni, S. Figini, A. Pichiecchio, M. Zanella, "Uncertainty quantification and control of kinetic models of tumour growth under clinical uncertainties", arXiv:2110.05814 (2021), Section 2 (transition scheme, Remark 1, Fokker–Planck limit and its equilibria), Section 3 (therapeutic protocols) and Section 5 (Theorem 5.1), <https://doi.org/10.48550/arXiv.2110.05814>.
