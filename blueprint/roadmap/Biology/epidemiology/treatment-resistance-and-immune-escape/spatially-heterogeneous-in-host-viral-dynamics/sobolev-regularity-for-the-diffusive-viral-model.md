# Sobolev regularity for the diffusive viral model

This page concerns the smoothness in space of solutions of the diffusive target-cell model of in-host viral dynamics. It asks how many weak derivatives the concentrations have at positive times when the initial data are only square integrable.

**Model.** Let $\Omega \subset \mathbb{R}^n$ be a bounded domain with smooth boundary. Uninfected target cells $T(t,x)$, infected cells $I(t,x)$ and free virions $V(t,x)$ diffuse and interact as in the standard in-host viral dynamics model, with a spatially varying supply of target cells:

$$\partial_t T - D_T \Delta T = \lambda(x) - \mu_T T - kTV,$$

$$\partial_t I - D_I \Delta I = kTV - \mu_I I,$$

$$\partial_t V - D_V \Delta V = N\mu_I I - \mu_V V,$$

for $x \in \Omega$, $t \ge 0$, with homogeneous Dirichlet boundary conditions (each component vanishes on $\partial\Omega$) or homogeneous Neumann boundary conditions (the outward normal derivative of each component vanishes on $\partial\Omega$) for all three components. Here $\partial_t$ is the partial derivative in time and $\Delta$ is the Laplacian in $x$. The constants $k, N, \mu_T, \mu_I, \mu_V, D_T, D_I, D_V > 0$ are as follows. $k$ is the infection rate per virion. $N$ is the burst size, the average number of new virions an infected cell produces over its lifespan. $\mu_T, \mu_I, \mu_V$ are the per capita death or clearance rates of target cells, infected cells and virions. $D_T, D_I, D_V$ are their diffusion coefficients. The supply rate of target cells is $\lambda \in C^\infty(\Omega)$ with $\lambda \ge 0$, $\lambda \not\equiv 0$. The initial data are $T(0,\cdot) = T_0$, $I(0,\cdot) = I_0$, $V(0,\cdot) = V_0$.

The components at time $t$ are the functions $T(t,\cdot)$, $I(t,\cdot)$ and $V(t,\cdot)$ on $\Omega$. $L^2(\Omega)$ is the space of square-integrable functions on $\Omega$. $H^m(\Omega)$ is the Sobolev space of functions in $L^2(\Omega)$ whose weak partial derivatives of every order up to $m$ also lie in $L^2(\Omega)$. $\mathbb{N}$ is the set of positive integers.

**Theorem.** Let $t^* > 0$, and let $T, I, V$ satisfy the problem on $(0, t^*) \times \Omega$. If the initial data lie in $L^2(\Omega)$, then for every $t \in (0, t^*)$ the components belong to $H^m(\Omega)$ for all $m \in \mathbb{N}$.

This result holds in every dimension $n$ and does not depend on the diffusion coefficients.

## Expansion

Regularity follows from energy estimates for the gradients, bootstrapped to every Sobolev order.

## Sources

- S. Pankavich and C. Parkinson, "Mathematical analysis of an in-host model of viral dynamics with spatial heterogeneity", arXiv:1508.07617 (2015): Theorem 2.3 (regularity), Section 2.2. <https://doi.org/10.48550/arXiv.1508.07617>. Published version: Discrete and Continuous Dynamical Systems - B 21(4) (2016), 1237–1257, <https://doi.org/10.3934/dcdsb.2016.21.1237>; the locator above refers to the arXiv version.
