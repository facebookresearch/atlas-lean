# Positivity and global existence for the diffusive target-cell model

This page concerns the diffusive target-cell model of in-host viral dynamics and the behaviour of its solution over long times. It asks whether the concentrations of target cells, infected cells and virions stay positive and bounded, and whether the solution can be continued to every finite time.

**Model.** Let $\Omega \subset \mathbb{R}^n$ be a bounded domain with smooth boundary. Uninfected target cells $T(t,x)$, infected cells $I(t,x)$ and free virions $V(t,x)$ diffuse and interact as in the standard in-host viral dynamics model, with a spatially varying supply of target cells:

$$\partial_t T - D_T \Delta T = \lambda(x) - \mu_T T - kTV,$$

$$\partial_t I - D_I \Delta I = kTV - \mu_I I,$$

$$\partial_t V - D_V \Delta V = N\mu_I I - \mu_V V,$$

for $x \in \Omega$, $t \ge 0$, with homogeneous Dirichlet boundary conditions (each component vanishes on $\partial\Omega$) or homogeneous Neumann boundary conditions (the outward normal derivative of each component vanishes on $\partial\Omega$) for all three components. Here $\partial_t$ is the partial derivative in time and $\Delta$ is the Laplacian in $x$. The constants $k, N, \mu_T, \mu_I, \mu_V, D_T, D_I, D_V > 0$ are as follows. $k$ is the infection rate per virion. $N$ is the burst size, the average number of new virions an infected cell produces over its lifespan. $\mu_T, \mu_I, \mu_V$ are the per capita death or clearance rates of target cells, infected cells and virions. $D_T, D_I, D_V$ are their diffusion coefficients. The supply rate of target cells is $\lambda \in C^\infty(\Omega)$ with $\lambda \ge 0$, $\lambda \not\equiv 0$. Initial data $T(0,\cdot) = T_0$, $I(0,\cdot) = I_0$, $V(0,\cdot) = V_0$ are continuous, positive and bounded on the closure $\overline{\Omega}$ of $\Omega$.

The solution is a triple $(T,I,V)$ that satisfies the equations, the boundary conditions and the initial conditions. For a function $f$ on $\Omega$, $\|f\|_\infty = \sup_{x \in \Omega} |f(x)|$ is its sup norm. $T(t)$ denotes the function $T(t,\cdot)$ on $\Omega$, and likewise for $I(t)$ and $V(t)$. The constant $C$ does not depend on $t^*$, but the constant $C_{t^*}$ may depend on $t^*$.

**Theorem.** For every $t^* > 0$ the solution exists on $(0, t^*) \times \Omega$, satisfies $T, I, V > 0$, and there are constants $C, C_{t^*} > 0$ with $\|T(t)\|_\infty \le C$ and $\|I(t)\|_\infty + \|V(t)\|_\infty \le C_{t^*}$ for all $t \in [0, t^*]$.

This result holds in every dimension $n$ and does not depend on the diffusion coefficients.

## Expansion

Positivity uses the parabolic maximum principle component by component. The bound on $T$ follows by comparing $T$ with the solution of the linear problem $\partial_t u - D_T\Delta u = \lambda(x) - \mu_T u$, since $-kTV \le 0$. The infection term appears with a minus sign in the $T$ equation and a plus sign in the $I$ equation: this exact transfer of mass prevents blow-up. If the sign in the $T$ equation were reversed, the system would behave like $u_t - \Delta u = uv$, $v_t - \Delta v = uv$, whose solutions can blow up in finite time.

## Sources

- S. Pankavich and C. Parkinson, "Mathematical analysis of an in-host model of viral dynamics with spatial heterogeneity", arXiv:1508.07617 (2015): Theorem 2.2 (positivity, bounds and global existence), Section 2.2. <https://doi.org/10.48550/arXiv.1508.07617>. Published version: Discrete and Continuous Dynamical Systems - B 21(4) (2016), 1237–1257, <https://doi.org/10.3934/dcdsb.2016.21.1237>; the locator above refers to the arXiv version.
