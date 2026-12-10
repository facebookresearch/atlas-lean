# Kinetic Buruli ulcer model: global existence

This page concerns the nondimensional cross-diffusion PDE–ODE system for bacteria, mycolactone, normal tissue and necrotic matter that comes from a kinetic (velocity-jump) description of Buruli ulcer spread. It asks whether classical solutions of this system exist for all times.

**Model.** *Mycobacterium ulcerans* (density $u$) invades skin tissue. It secretes the toxin mycolactone (concentration $m$), which destroys normal tissue ($v$) and turns it into necrotic matter ($n$). Bacteria move by diffusion with a tensor $\mathbb{D}_u(x)$ and by haptotaxis toward necrotic matter and normal tissue. The tactic sensitivity is damped by crowding, $a(v,n) = (1+n+v)^{-2}$. Bacteria proliferate logistically with a necrosis-dependent rate. After a parabolic scaling of a kinetic (velocity-jump) description, the nondimensional system on a bounded smooth domain $\Omega\subset\mathbb{R}^d$ reads

$$u_t = \nabla\cdot(\mathbb{D}_u\nabla u) - \nabla\cdot\big(a(v,n)\mathbb{D}_u\gamma_1 u\nabla n\big) - \nabla\cdot\big(a(v,n)\mathbb{D}_u\gamma_2 u\nabla v\big) + \frac{n}{1+n}u(1-u-v-n),$$

$$m_t = \Delta m + \frac{\delta u}{1+u} - \lambda m,\qquad v_t = -\beta_1 m v,\qquad n_t = \beta_2 m v - \gamma n,$$

with no-flux boundary conditions and initial data $u_0$, $m_0$, $v_0$, $n_0$ at $t=0$. Here the positive constants $\gamma_1$ and $\gamma_2$ carry the turning-rate weight from the kinetic level, and $\delta$, $\lambda$, $\beta_1$, $\beta_2$ and $\gamma$ are positive constants.

**Assumptions.** (A1) $\mathbb{D}_u \in \big(C^{2,\rho}(\Omega)\cap C(\overline\Omega)\big)^{d\times d}$ for some $\rho\in(0,1)$, and it is uniformly elliptic: $\xi^{\top}\mathbb{D}_u(x)\xi \ge \Lambda|\xi|^2$ for some $\Lambda>0$ and all $x\in\Omega$, $\xi\in\mathbb{R}^d$. The initial data are nonnegative, with $u_0 \in W^{1,\infty}(\Omega)$ and $m_0, v_0, n_0 \in W^{2,\infty}(\Omega)$ satisfying the boundary compatibility conditions.

**Theorem.** Under (A1), the system has a nonnegative classical solution $(u, m, v, n)$ that exists globally in time.

## Expansion

The proof follows the strategy for chemotaxis–haptotaxis systems. It combines local existence with a blow-up dichotomy, $L^\infty$ bounds on $m$, $\nabla m$, $v$, $n$ and their gradients, and $L^p$ energy estimates for $u$ for all $p$. A Moser iteration upgrades the $L^p$ estimates to an $L^\infty$ bound on $u$ on every finite time interval, which together with the dichotomy rules out blow-up.

## Sources

- S. Chettiparambil Mohanan, C. Surulescu and N. N. Pelen, "Mathematical modeling of Buruli ulcer spread", arXiv:2503.14230 (2025), Theorem 3.8, <https://doi.org/10.48550/arXiv.2503.14230>.
