# Exponential L2 stability of core–shell oxygen

This page concerns the long-time behaviour of the oxygen concentration in a core–shell transplant. It asks whether every oxygen profile approaches the stationary profile in the mean-square norm, and at what rate.

**Setting.** Transplanted cells occupy a core $\Omega_1$ surrounded by a protective shell $\Omega_2$; $\Omega=\Omega_1\cup\Gamma\cup\Omega_2\subset\mathbb R^N$ ($N\ge2$, $N=3$ in applications) is bounded, $\Gamma=\partial\Omega_1$ is a closed connected $C^2$ hypersurface and $S=\partial\Omega$ is the outer boundary, of class $C^{1,1}$. (The source takes $\Gamma$ and $S$ piecewise $C^1$; the $H^2$ regularity up to $S$ required by $D(A)$ below, which its proof takes from standard elliptic regularity, needs more than a piecewise $C^1$ outer boundary, and $C^{1,1}$ suffices.) After a linear change of variables the non-dimensional oxygen variable $u$ satisfies

$$\partial_tu-b\,\Delta u=\mathbb 1_{\Omega_1}\varphi(u)\quad\text{in }(\Omega\setminus\Gamma)\times(0,T),\qquad u|_S=0,\qquad [u]_\Gamma=0,\qquad [b\,\nabla u\cdot\nu]_\Gamma=0,$$

with piecewise constant diffusivity $b=b_1$ in $\overline\Omega_1$, $b=b_2$ in $\Omega_2$ ($b_1,b_2>0$), a Dirichlet condition expressing a stable oxygen supply outside, continuity of concentration and flux across $\Gamma$, and Michaelis–Menten consumption only in the core. Here $\mathbb 1_{\Omega_1}$ is the indicator function of $\Omega_1$, $[\cdot]_\Gamma$ is the jump across $\Gamma$ (the trace from $\Omega_2$ minus the trace from $\Omega_1$), $\nu$ is the unit normal on $\Gamma$ pointing into $\Omega_2$, and

$$\varphi(z)=\begin{cases}\dfrac{c_0-z}{c_1-z},& z\le c_0,\\[4pt] 0,& z>c_0,\end{cases}\qquad 0<c_0<c_1,$$

where $z>c_0$ corresponds to zero oxygen (cells dying from hypoxia, no consumption). The function $\varphi$ is decreasing, takes values in $[0,1)$, is Lipschitz with constant $1/(c_1-c_0)$, and satisfies $z\varphi(z)\le c_0$.

Let $V=H^1_0(\Omega)$, $H=L^2(\Omega)$, $A(u)=-b\Delta u-\mathbb 1_{\Omega_1}\varphi(u)$ with domain $D(A)$ of $u\in V$ that are $H^2$ on each $\Omega_i$ and satisfy the flux condition.

A solution is the solution $u$ of $u'+A(u)=0$ on $[0,\infty)$ with $u(0)=u_0\in D(A)$ given by [Well-posedness of the core–shell oxygen equation](well-posedness-of-the-core-shell-oxygen-equation.md). The function $u^*\in V$ is the stationary solution, a time-independent weak solution ($\int_\Omega b\,\nabla u^*\cdot\nabla h\,dx=\int_{\Omega_1}\varphi(u^*)\,h\,dx$ for all $h\in V$), unique by [Unique stationary core–shell oxygen profile](unique-stationary-core-shell-oxygen-profile.md).

**Theorem.** For every solution there is $\beta>0$ with

$$\lim_{t\to\infty}e^{\beta t}\,\|u(t)-u^*\|_{L^2(\Omega)}=0.$$

## Expansion

Testing the difference $u-u^*$ against itself and using the monotonicity of $-\varphi$ with Poincaré's inequality gives $\frac{d}{dt}\|u-u^*\|_H^2\le-2\lambda_1\min(b_1,b_2)\|u-u^*\|_H^2$. Here $\lambda_1>0$ is the smallest eigenvalue of $-\Delta$ on $\Omega$ with zero Dirichlet data. Grönwall's inequality completes the argument.

## Sources

- T. G. de Jong, G. Prokert, A. E. Sterk, "Reaction-diffusion transport into core-shell geometry: Well-posedness and stability of stationary solutions", arXiv:2305.03397 (2023), Theorem 4.4 (Section 4), <https://doi.org/10.48550/arXiv.2305.03397>.
