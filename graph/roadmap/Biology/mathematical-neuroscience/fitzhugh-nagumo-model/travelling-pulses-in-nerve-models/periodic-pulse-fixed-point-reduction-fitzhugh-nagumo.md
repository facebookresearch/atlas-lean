# Fixed-point reduction for periodic FitzHugh-Nagumo travelling pulses

Let $f(r) = r(r - a)(1 - r)$ with $0 < a < \tfrac12$, $\epsilon, \gamma, \ell > 0$, $c > 0$, and $\eta = \ell/(2\pi)$. For $\ell$-periodic profiles $\phi_1(y) = \varphi(y/\eta)$ and $\phi_2(y) = \psi(y/\eta)$, the travelling-wave equations become the $2\pi$-periodic system

$$\eta^{-2}\varphi'' + c\eta^{-1}\varphi' = \psi - f(\varphi), \qquad c\eta^{-1}\psi' = \epsilon(\gamma\psi - \varphi).$$

Write $\langle h \rangle = (2\pi)^{-1}\int_0^{2\pi} h(x)\,dx$, $\mathrm{I}_0 h = h - \langle h \rangle$, $D = d/dx$, and let $D^{-1}h$ be the unique zero-average $2\pi$-periodic antiderivative of a zero-average continuous function $h$. For $\rho > 0$, let $\mathcal{S}_\rho = \{x \in \mathbb{C} : |\operatorname{Im} x| < \rho\}$, and let $\mathcal{F}$ be the Banach space of $2\pi$-periodic real-analytic functions $h(x) = \sum_{k=0}^\infty h_k \cos(kx) + \sum_{k=1}^\infty h_{-k} \sin(kx)$ extending continuously to $\overline{\mathcal{S}_\rho}$ with finite norm $\lVert h \rVert = \sum_{k=-\infty}^\infty |h_k| \cosh(\rho k)$, setting $\mathcal{F}_0 = \mathrm{I}_0\mathcal{F}$ and $Q(g, h) = \sum_k g_k h_k$.

If $(\varphi, \psi)$ is a $2\pi$-periodic solution with speed $c > 0$ whose mean $\langle \varphi \rangle$ is uniquely determined by $\varphi_0 = \mathrm{I}_0 \varphi$ via the zero-average condition $\langle \gamma f(\varphi) - \varphi \rangle = 0$, then setting $\kappa = \eta(c - c^{-1}\epsilon\gamma)$ and $N_c(\varphi_0) = -f(\varphi) + \epsilon\gamma\varphi_0 + \epsilon c^{-1}\eta D^{-1}[\gamma f(\varphi) - \varphi]$, the system reduces to the fixed-point equation

$$\varphi_0 = \mathcal{N}_c(\varphi_0), \qquad \mathcal{N}_c(\varphi_0) = \eta^2 (D^2 - \kappa^2 \mathrm{I})^{-1}(\mathrm{I} - \kappa D^{-1})\mathrm{I}_0 N_c(\varphi_0),$$

with $\psi$ recovered from $\langle \psi \rangle = \langle f(\varphi) \rangle$ and $c(\psi - \langle \psi \rangle) = \epsilon\gamma[\eta^{-1}\varphi' + c\varphi_0] + \epsilon\eta D^{-1}[\gamma f(\varphi) - \varphi]$. Translation equivariance of $\mathcal{N}_c$ implies $D\mathcal{N}_c(\varphi_0)\varphi_0' = \varphi_0'$ at any differentiable fixed point. Moreover, for Fourier polynomials $p_0, p_1 \in \mathcal{F}_0$ with $Q(p_1, p_1) = 1$, orthogonal projection $\mathbb{P}g = g - Q(g, p_1)p_1$, $\mathcal{N}'_c = \mathbb{P}\mathcal{N}_c$, and continuous linear operator $A$ on $\mathcal{F}_0$ defining the quasi-Newton map

$$\mathcal{M}_c(h) = h + \mathcal{N}'_c(p_0 + Ah) - (p_0 + Ah), \qquad h \in \mathcal{F}_0,$$

a fixed point $h \in \mathcal{F}_0$ of $\mathcal{M}_c$ yields $g_c = p_0 + Ah$ satisfying $g_c = \mathcal{N}'_c(g_c)$, and $g_c$ is a fixed point of $\mathcal{N}_c$ if and only if $Q(\mathcal{N}_c(g_c), p_1) = 0$.

## Expansion

- Verify invertibility of $D^2 + \kappa D$ on $\mathcal{F}_0$ and the factorization $(D^2 + \kappa D)^{-1} = (D^2 - \kappa^2 \mathrm{I})^{-1}(\mathrm{I} - \kappa D^{-1})$.

## Sources

- G. Arioli and H. Koch, *Existence and stability of traveling pulse solutions of the FitzHugh–Nagumo equation*, Nonlinear Anal. 113 (2015), 51–70, Section 2.1, Eqs. (2.1)–(2.13), <https://doi.org/10.1016/j.na.2014.09.023>.
- Source misprint note: Eq. (2.12) on p. 6 prints $Q(\mathcal{N}'_c(g_c), p_1) = 0$, which vanishes identically by Eq. (2.11) ($\mathbb{P}g = g - Q(g, p_1)p_1$, $Q(p_1, p_1) = 1$); the stated unprojected condition $Q(\mathcal{N}_c(g_c), p_1) = 0$ is required for $\mathcal{N}_c(g_c) - g_c = Q(\mathcal{N}_c(g_c), p_1)p_1$ to vanish.
