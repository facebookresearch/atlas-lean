# Multipopulation G-ISS Lyapunov criterion

This page considers several populations in continuous time. Each population lives on its own simplex with its own incentive and its own Riemannian metric built from escort functions. The page asks when the sum of the populations' metric divergences is a local Lyapunov function for the joint dynamic.

**Setting.** Populations are indexed by $\alpha = 1,\dots,m$. The state of population $\alpha$ is $x_\alpha = (x_{1,\alpha},\dots,x_{n_\alpha,\alpha})$ in the simplex $\Delta_{n_\alpha} = \{y \in \mathbb R^{n_\alpha} : y_i \ge 0,\ \sum_i y_i = 1\}$. The joint state is $x = (x_\alpha)_\alpha$, and $\hat x = (\hat x_\alpha)_\alpha$ is an interior joint state (every $\hat x_{i,\alpha} > 0$). Population $\alpha$ has an incentive $\varphi_\alpha : \Delta_{n_\alpha} \to \mathbb R^{n_\alpha}$.

An **escort function** is a function $e : (0,1] \to \mathbb R$ that is nondecreasing and strictly positive, and its **escort logarithm** is $\log_e(y) = \int_1^y dv/e(v)$. Population $\alpha$ has a diagonal Riemannian metric $G_\alpha$ whose components have reciprocals that are escort functions: $(G_\alpha)_{ij}(x_\alpha) = \delta_{ij}/e_{i,\alpha}(x_{i,\alpha})$ for escort functions $e_{i,\alpha}$, where $\delta_{ij}$ is the Kronecker delta. The Shahshahani metric is the case $e_{i,\alpha}(y) = y$.

With $\mathbf 1$ the vector of ones, let $\hat G_\alpha(x_\alpha) = G_\alpha^{-1}\mathbf 1 / \sum_j(G_\alpha^{-1}\mathbf 1)_j$, so $\hat G_{i,\alpha} = e_{i,\alpha}(x_{i,\alpha})/\sum_j e_{j,\alpha}(x_{j,\alpha})$. The continuous-time multiple-population metric incentive dynamic is

$$\dot x_{i,\alpha} = \varphi_{i,\alpha}(x_\alpha) - \hat G_{i,\alpha}(x_\alpha)\sum_j\varphi_{j,\alpha}(x_\alpha).$$

The divergence of population $\alpha$ is

$$D_{G_\alpha}(\hat x_\alpha\|x_\alpha) = \sum_i\int_{x_{i,\alpha}}^{\hat x_{i,\alpha}}\bigl(\log_{e_{i,\alpha}}(v) - \log_{e_{i,\alpha}}(x_{i,\alpha})\bigr)\,dv.$$

It is zero at $\hat x_\alpha$ and positive at every other interior $x_\alpha$. For the Shahshahani metric it is the Kullback–Leibler divergence $\sum_i\hat x_{i,\alpha}\log(\hat x_{i,\alpha}/x_{i,\alpha})$.

Here $u\cdot w = \sum_i u_iw_i$, so $\varphi_\alpha(x_\alpha)\cdot G_\alpha(x_\alpha)(\hat x_\alpha - x_\alpha) = \sum_i\varphi_{i,\alpha}(x_\alpha)(\hat x_{i,\alpha} - x_{i,\alpha})/e_{i,\alpha}(x_{i,\alpha})$. "Near $\hat x$" means for all $x \ne \hat x$ in a neighbourhood of $\hat x$. A **local Lyapunov function** at $\hat x$ is a function that is zero at $\hat x$, positive at every other point of a neighbourhood of $\hat x$, and has negative derivative along the dynamic at those points.

**Theorem.** Let each $G_\alpha$ be a diagonal metric as above. For several populations in continuous time, each with its own metric, $\sum_\alpha D_{G_\alpha}(\hat x_\alpha\|x_\alpha)$ is a local Lyapunov function if and only if $\sum_\alpha\varphi_\alpha(x_\alpha)\cdot G_\alpha(x_\alpha)(\hat x_\alpha - x_\alpha) > 0$ near $\hat x$.

**Note on the source.** The source states this for general metrics, with the divergence $\sum_{i,j}\int_{x_i}^{\hat x_i}\bigl((\log G)_{ij}(v) - (\log G)_{ij}(\hat x_i)\bigr)\,dv$, where $(\log G)_{ij}(y) = \int_1^y G_{ij}(v)\,dv$. That expression is negative away from $\hat x$, even for the Shahshahani metric. So this page uses the escort divergence above and keeps to diagonal metrics, for which the condition on the components has a meaning.

## Expansion

Escort and metric versions of the classical KL computation replace $\log$ by the escort logarithm $\int_1^x dv/e(v)$, and the same computation goes through. Here $\partial D_{G_\alpha}/\partial x_{i,\alpha} = -(\hat x_{i,\alpha} - x_{i,\alpha})/e_{i,\alpha}(x_{i,\alpha})$. The term with $\hat G_\alpha$ drops out because $\sum_i(\hat x_{i,\alpha} - x_{i,\alpha}) = 0$, so along the dynamic $\frac{d}{dt}\sum_\alpha D_{G_\alpha} = -\sum_\alpha\varphi_\alpha(x_\alpha)\cdot G_\alpha(x_\alpha)(\hat x_\alpha - x_\alpha)$.

## Sources

- Marc Harper, Dashiell E. A. Fryer, "Stability of Evolutionary Dynamics on Time Scales", arXiv (2012), arXiv:1210.5539. Section "Time-Scale Lyapunov functions for Adaptive Dynamics", Theorem 6. <https://doi.org/10.48550/arXiv.1210.5539>. Published version: "Lyapunov Functions for Time-Scale Dynamics on Riemannian Geometries of the Simplex", Dynamic Games and Applications 5(3) (2015), 318–333, <https://doi.org/10.1007/s13235-014-0124-0>; locators above refer to the arXiv version.
