# Smooth Geometry

The [geometry](geometry.md) of a moving membrane consists of a function $L$ on $\mathbb{R}^3$, for every time $t \in \mathbb{R}$ a function $\ell_t$ on $\mathbb{R}^3$ and a homeomorphism $X_t$ of $\mathbb{R}^3$, and a reference time $t_0$. The outer domain is $\Omega = \{L < 0\}$, the membrane is $\Gamma_t = \{\ell_t = 0\}$, and the intracellular and the extracellular region are

$$
\Omega_i(t) = \Omega \cap \{\ell_t < 0\}, \qquad \Omega_e(t) = \Omega \cap \{\ell_t > 0\}.
$$

The geometry is *smooth* on the interval $[a, b]$ if $t_0 \in [a, b]$ and the following hold, where smooth functions are infinitely differentiable.

- $\Omega$ is nonempty and bounded, $L$ is smooth, and $\nabla L \ne 0$ on the boundary $\partial\Omega$.
- $\ell_t(x)$, $X_t(x)$ and $X_t^{-1}(x)$ are smooth in $(t, x)$ at every point of $[a, b] \times \mathbb{R}^3$.
- $X_{t_0}$ is the identity, and for every $t \in [a, b]$ the map $X_t$ carries $\Omega_i(t_0)$, $\Omega_e(t_0)$ and $\Gamma_{t_0}$ onto $\Omega_i(t)$, $\Omega_e(t)$ and $\Gamma_t$.
- For every $t \in [a, b]$, the membrane $\Gamma_t$ is compact, nonempty and of finite area, and $\nabla \ell_t \ne 0$ on $\Gamma_t$.
- For every $t \in [a, b]$, the closure of $\Omega_i(t)$ lies in $\Omega$, the boundary of $\Omega_i(t)$ is $\Gamma_t$, and the boundary of $\Omega_e(t)$ is $\Gamma_t \cup \partial\Omega$.

## Sources

- Y. Mori, C. Liu, R. S. Eisenberg, "A Model of Electrodiffusion and Osmotic Water Flow and its Energetic Structure" (2011), Section 2.1 and Theorem 2.1. <https://doi.org/10.48550/arXiv.1101.5193>
