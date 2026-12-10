# Local existence for the diffusive viral model

This page concerns the reaction-diffusion model of in-host viral dynamics for target cells, infected cells and free virions on a bounded domain. It asks whether the initial-boundary value problem has a classical solution for a short time, and whether that solution is unique.

**Model.** Let $\Omega \subset \mathbb{R}^n$ be a bounded domain with smooth boundary. Uninfected target cells $T(t,x)$, infected cells $I(t,x)$ and free virions $V(t,x)$ diffuse and interact as in the standard in-host viral dynamics model, with a spatially varying supply of target cells:

$$\partial_t T - D_T \Delta T = \lambda(x) - \mu_T T - kTV,$$

$$\partial_t I - D_I \Delta I = kTV - \mu_I I,$$

$$\partial_t V - D_V \Delta V = N\mu_I I - \mu_V V,$$

for $x \in \Omega$, $t \ge 0$, with homogeneous Dirichlet boundary conditions (each component vanishes on $\partial\Omega$) or homogeneous Neumann boundary conditions (the outward normal derivative of each component vanishes on $\partial\Omega$) for all three components. Here $\partial_t$ is the partial derivative in time and $\Delta$ is the Laplacian in $x$. The constants $k, N, \mu_T, \mu_I, \mu_V, D_T, D_I, D_V > 0$ are as follows. $k$ is the infection rate per virion. $N$ is the burst size, the average number of new virions an infected cell produces over its lifespan. $\mu_T, \mu_I, \mu_V$ are the per capita death or clearance rates of target cells, infected cells and virions. $D_T, D_I, D_V$ are their diffusion coefficients. The supply rate of target cells is $\lambda \in C^\infty(\Omega)$ with $\lambda \ge 0$, $\lambda \not\equiv 0$. Initial data $T(0,\cdot) = T_0$, $I(0,\cdot) = I_0$, $V(0,\cdot) = V_0$ are continuous, positive and bounded on the closure $\overline{\Omega}$ of $\Omega$.

A classical solution on $(0,t^*)$ is a triple $(T,I,V)$ that satisfies the equations, the boundary conditions and the initial conditions, with each component in $C^1((0,t^*); C^2(\Omega))$. This is the space of functions of $t \in (0,t^*)$ that are continuously differentiable, with values in the twice continuously differentiable functions on $\Omega$. The solution is positive when $T, I, V > 0$. The value $t^* = \infty$ is allowed.

**Theorem.** There is $t^* \in (0, \infty]$ such that the problem has a unique positive classical solution with each component in $C^1((0,t^*); C^2(\Omega))$.

This corrects Theorem 2.1 of arXiv:1508.07617, which prints $t^* \in [0,\infty]$; the value $t^*=0$ would assert nothing, and the source's contraction argument gives a positive existence time. This result holds in every dimension $n$ and does not depend on the diffusion coefficients.

## Expansion

Local existence follows from the contraction mapping principle applied to the mild (heat-semigroup) formulation.

## Sources

- S. Pankavich and C. Parkinson, "Mathematical analysis of an in-host model of viral dynamics with spatial heterogeneity", arXiv:1508.07617 (2015): Theorem 2.1 (local existence), Section 2.2. <https://doi.org/10.48550/arXiv.1508.07617>. Published version: Discrete and Continuous Dynamical Systems - B 21(4) (2016), 1237–1257, <https://doi.org/10.3934/dcdsb.2016.21.1237>; the locator above refers to the arXiv version.
