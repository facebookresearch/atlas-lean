# Planar cell-bulk model: long-time limit system

This page concerns the reduced memory system for $N$ small cells in the plane that exchange a signalling molecule with a bulk diffusion field. It asks which equations the long-time limits of the source strengths and of the intracellular states satisfy.

**Setting.** $N$ small cells of radius $\varepsilon$, centred at well-separated points $x_j\in\mathbb R^2$, exchange a signalling molecule with a bulk field $U(x,t)$ that diffuses with diffusivity $D$, degrades at rate $\sigma$ and starts from $U(x,0)=0$. Only the first intracellular species $u_{1j}$ of $\mathbf u_j=(u_{1j},\dots,u_{mj})^\top\in\mathbb R^m$ is secreted and absorbed, with permeabilities $d_{2j}$ (efflux) and $d_{1j}$ (influx), and $\mathbf F_j$ are the intracellular reaction kinetics. As $\varepsilon\to0$ the intracellular states and the source strengths $B_j(t)$ obey the reduced system

$$\frac{d\mathbf u_j}{dt}=\mathbf F_j(\mathbf u_j)+\mathbf e_1B_j(t),$$

$$\int_0^tB_j'(\tau)E_1\bigl(\sigma(t-\tau)\bigr)d\tau=\eta_jB_j(t)+\gamma_ju_{1j}(t)+\sum_{k\ne j}\int_0^t\frac{B_k(\tau)e^{-\sigma(t-\tau)}}{t-\tau}e^{-|x_j-x_k|^2/(4D(t-\tau))}d\tau,$$

where $\mathbf e_1=(1,0,\dots,0)^\top$, $E_1$ is the exponential integral, $\nu=-1/\log\varepsilon$, $\gamma_e$ is Euler's constant, $\eta_j=2\bigl(\frac1\nu+\frac D{d_{1j}}+\log(2\sqrt{D/\sigma})-\gamma_e\bigr)$ and $\gamma_j=4\pi Dd_{2j}/d_{1j}$. Let $K_0$ be the modified Bessel function of the second kind of order zero.

**Proposition.** Suppose that $B_j(0)=0$, and that $B_j(t)$ and $\mathbf u_j(t)$ are bounded for $t\ge0$ and converge as $t\to\infty$, for each $j$. Bounded limits $B_j\to B_{j\infty}$, $\mathbf u_j\to\mathbf u_{j\infty}$ satisfy an $N(m+1)$-dimensional nonlinear algebraic system with the modified Bessel Green's matrix,
$$\mathbf F_j(\mathbf u_{j\infty})+\mathbf e_1B_{j\infty}=0,\qquad \eta_jB_{j\infty}+2\sum_{k\ne j}B_{k\infty}K_0\Bigl(\sqrt{\sigma/D}\,|x_j-x_k|\Bigr)=-\gamma_j\,\mathbf e_1^\top\mathbf u_{j\infty},\qquad j=1,\dots,N.$$

## Sources

- Merlin Pelz and Michael J. Ward, "Synchronized Memory-Dependent Intracellular Oscillations for a Cell-Bulk ODE-PDE Model in $\mathbb{R}^2$", arXiv:2409.00623 (2024), Section 4, Proposition 2, <https://doi.org/10.48550/arXiv.2409.00623>.
