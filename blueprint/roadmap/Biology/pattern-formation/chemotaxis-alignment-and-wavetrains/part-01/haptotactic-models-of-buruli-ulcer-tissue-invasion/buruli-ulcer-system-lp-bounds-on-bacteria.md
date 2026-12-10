# Buruli ulcer system: Lp bounds on bacteria

This page concerns the bacterial density in the nondimensional kinetic-derived Buruli ulcer system. It asks whether every $L^p$ norm of the bacterial density stays controlled for all times at which the classical solution exists.

**Model.** *Mycobacterium ulcerans* (density $u$) invades skin tissue. It secretes the toxin mycolactone (concentration $m$), which destroys normal tissue ($v$) and turns it into necrotic matter ($n$). Bacteria move by diffusion with a tensor $\mathbb{D}_u(x)$ and by haptotaxis toward necrotic matter and normal tissue. The tactic sensitivity is damped by crowding, $a(v,n) = (1+n+v)^{-2}$. Bacteria proliferate logistically with a necrosis-dependent rate. After a parabolic scaling of a kinetic (velocity-jump) description, the nondimensional system on a bounded smooth domain $\Omega\subset\mathbb{R}^d$ reads

$$u_t = \nabla\cdot(\mathbb{D}_u\nabla u) - \nabla\cdot\big(a(v,n)\mathbb{D}_u\gamma_1 u\nabla n\big) - \nabla\cdot\big(a(v,n)\mathbb{D}_u\gamma_2 u\nabla v\big) + \frac{n}{1+n}u(1-u-v-n),$$

$$m_t = \Delta m + \frac{\delta u}{1+u} - \lambda m,\qquad v_t = -\beta_1 m v,\qquad n_t = \beta_2 m v - \gamma n,$$

with no-flux boundary conditions and initial data $u_0$, $m_0$, $v_0$, $n_0$ at $t=0$. Here the positive constants $\gamma_1$ and $\gamma_2$ carry the turning-rate weight from the kinetic level, and $\delta$, $\lambda$, $\beta_1$, $\beta_2$ and $\gamma$ are positive constants.

**Assumptions.** (A1) $\mathbb{D}_u \in \big(C^{2,\rho}(\Omega)\cap C(\overline\Omega)\big)^{d\times d}$ for some $\rho\in(0,1)$, and it is uniformly elliptic: $\xi^{\top}\mathbb{D}_u(x)\xi \ge \Lambda|\xi|^2$ for some $\Lambda>0$ and all $x\in\Omega$, $\xi\in\mathbb{R}^d$. The initial data are nonnegative, with $u_0 \in W^{1,\infty}(\Omega)$ and $m_0, v_0, n_0 \in W^{2,\infty}(\Omega)$ satisfying the boundary compatibility conditions.

**Notation.** $(u,m,v,n)$ is a nonnegative classical solution on $[0,T_{\max})\times\Omega$, where $T_{\max}\in(0,\infty]$ is its maximal existence time, and $\|u(t)\|_{L^p}$ is the norm of $u(t,\cdot)$ in $L^p(\Omega)$. "Stays bounded" means that there is a constant $C>0$, which may depend on $p$, with $\|u(t)\|_{L^p}\le C$ for all $t\in(0,T_{\max})$.

**Lemma.** Under (A1), for every $p > 1$, $\|u(t)\|_{L^p}$ stays bounded on $(0, T_{\max})$.

## Expansion

The ODEs for $v$ and $n$ are solved explicitly in terms of $m$: $v = v_0 e^{-\beta_1\int_0^t m}$ is bounded by $v_0$, and $n$ is controlled by $\int m$. With $\nabla m$, hence $\nabla v$ and $\nabla n$, in $L^\infty$, the saturating factor $a(v,n)$ and the logistic damping $-u^2 n/(1+n)$ allow $L^p$ energy estimates for $u$ for all $p$.

## Sources

- S. Chettiparambil Mohanan, C. Surulescu and N. N. Pelen, "Mathematical modeling of Buruli ulcer spread", arXiv:2503.14230 (2025), Lemma 3.6, <https://doi.org/10.48550/arXiv.2503.14230>.
