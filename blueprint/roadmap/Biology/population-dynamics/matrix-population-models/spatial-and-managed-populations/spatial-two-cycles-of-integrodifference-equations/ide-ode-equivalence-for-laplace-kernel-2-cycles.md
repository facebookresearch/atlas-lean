# IDE-ODE equivalence for Laplace-kernel 2-cycles

This page relates the two-cycle equations of an integrodifference equation with the Laplace dispersal kernel to a second-order system of ordinary differential equations in the spatial variable.

**Setting.** Let $F\in C^2(\mathbb{R})$ be a growth map $F:\mathbb{R}\to\mathbb{R}$ and consider the integrodifference equation

$$N_{t+1}(x)=QN_t=\int_{\mathbb{R}}K(x-y)\,F(N_t(y))\,dy$$

with the Laplace dispersal kernel $K(u)=\tfrac{\sigma}{2}e^{-\sigma|u|}$, $\sigma>0$. So for a function $N:\mathbb{R}\to\mathbb{R}$, $Q[N](x)=\int_{\mathbb{R}}K(x-y)\,F(N(y))\,dy$. For a function $N$ of the spatial variable, $\ddot N$ denotes its second derivative, and $C^2$ is the class of twice continuously differentiable functions $\mathbb{R}\to\mathbb{R}$.

**Theorem.** Let $N,M:\mathbb{R}\to\mathbb{R}$ be bounded and continuous. Then $N=Q[M]$ and $M=Q[N]$ hold if and only if $N,M\in C^2$ and
$$\ddot N=\sigma^2\big(N-F(M)\big),\qquad \ddot M=\sigma^2\big(M-F(N)\big).$$

## Expansion

The Laplace kernel is the Green's function of $\sigma^2-\partial_x^2$ on $\mathbb{R}$: for bounded continuous $g$, $w=K*g$ is the unique bounded solution of $w-\sigma^{-2}\ddot w=g$. Applying this to $N=K*(F\circ M)$ and $M=K*(F\circ N)$ gives the second-order system, and conversely a bounded $C^2$ solution of the ODE recovers the convolution identities.

## Sources

- K. Church, K. Constantineau, J.-P. Lessard, "Spatially inhomogeneous two-cycles in an integrodifference equation", *SIAM Journal on Applied Dynamical Systems* 25(4) (2026), 2686–2736, Theorem 2.1 (Section 2.1), <https://doi.org/10.1137/25m1814347> (preprint arXiv:2510.21134).
