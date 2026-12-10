# Buruli ulcer system: local existence and blow-up

This page concerns the nondimensional kinetic-derived Buruli ulcer system for bacteria, mycolactone, normal tissue and necrotic matter. It asks whether classical solutions exist on a short time interval, and what must happen to them if they stop existing at a finite time.

**Model.** *Mycobacterium ulcerans* (density $u$) invades skin tissue. It secretes the toxin mycolactone (concentration $m$), which destroys normal tissue ($v$) and turns it into necrotic matter ($n$). Bacteria move by diffusion with a tensor $\mathbb{D}_u(x)$ and by haptotaxis toward necrotic matter and normal tissue. The tactic sensitivity is damped by crowding, $a(v,n) = (1+n+v)^{-2}$. Bacteria proliferate logistically with a necrosis-dependent rate. After a parabolic scaling of a kinetic (velocity-jump) description, the nondimensional system on a bounded smooth domain $\Omega\subset\mathbb{R}^d$ reads

$$u_t = \nabla\cdot(\mathbb{D}_u\nabla u) - \nabla\cdot\big(a(v,n)\mathbb{D}_u\gamma_1 u\nabla n\big) - \nabla\cdot\big(a(v,n)\mathbb{D}_u\gamma_2 u\nabla v\big) + \frac{n}{1+n}u(1-u-v-n),$$

$$m_t = \Delta m + \frac{\delta u}{1+u} - \lambda m,\qquad v_t = -\beta_1 m v,\qquad n_t = \beta_2 m v - \gamma n,$$

with no-flux boundary conditions and initial data $u_0$, $m_0$, $v_0$, $n_0$ at $t=0$. Here the positive constants $\gamma_1$ and $\gamma_2$ carry the turning-rate weight from the kinetic level, and $\delta$, $\lambda$, $\beta_1$, $\beta_2$ and $\gamma$ are positive constants.

**Assumptions.** (A1) $\mathbb{D}_u \in \big(C^{2,\rho}(\Omega)\cap C(\overline\Omega)\big)^{d\times d}$ for some $\rho\in(0,1)$, and it is uniformly elliptic: $\xi^{\top}\mathbb{D}_u(x)\xi \ge \Lambda|\xi|^2$ for some $\Lambda>0$ and all $x\in\Omega$, $\xi\in\mathbb{R}^d$. The initial data are nonnegative, with $u_0 \in W^{1,\infty}(\Omega)$ and $m_0, v_0, n_0 \in W^{2,\infty}(\Omega)$ satisfying the boundary compatibility conditions.

**Notation.** $T_{\max}\in(0,\infty]$ is the maximal existence time, the supremum of the times $T$ for which a classical solution exists on $[0,T)$. At a time $t$, $\|u\|_{L^\infty}$ is the norm of $u(t,\cdot)$ in $L^\infty(\Omega)$, and for $f = m, v, n$ the norm $\|f\|_{W^{1,\infty}} = \|f(t,\cdot)\|_{L^\infty(\Omega)} + \|\nabla f(t,\cdot)\|_{L^\infty(\Omega)}$.

**Lemma.** Under (A1), local classical solutions exist, and either $T_{\max} = \infty$ or $\|u\|_{L^\infty} + \|m\|_{W^{1,\infty}} + \|v\|_{W^{1,\infty}} + \|n\|_{W^{1,\infty}}$ is unbounded as $t\uparrow T_{\max}$.

## Expansion

Local existence comes from a fixed-point argument on a bounded convex set of bacterial densities.

## Sources

- S. Chettiparambil Mohanan, C. Surulescu and N. N. Pelen, "Mathematical modeling of Buruli ulcer spread", arXiv:2503.14230 (2025), Lemma 3.1, <https://doi.org/10.48550/arXiv.2503.14230>.
