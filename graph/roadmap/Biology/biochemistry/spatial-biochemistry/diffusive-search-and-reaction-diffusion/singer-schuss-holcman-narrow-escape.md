# Singer-Schuss-Holcman-Eisenberg theorem: leading-order mean first passage time through a small absorbing window

A Brownian particle confined to a bounded three-dimensional domain with reflecting walls escapes through a small absorbing window of radius a after a mean time asymptotic to the domain volume divided by 4aD.

Let $\Omega\subset\mathbb R^3$ be a bounded domain with smooth boundary, and let the boundary contain a small circular absorbing window $\partial\Omega_a$ of radius $a>0$ centred at a boundary point, the rest of the boundary being reflecting. Let $u(x)$ be the mean first passage time to $\partial\Omega_a$ of Brownian motion with diffusion coefficient $D>0$ started at $x$, so that $D\Delta u=-1$ in $\Omega$, $u=0$ on $\partial\Omega_a$ and $\partial_nu=0$ elsewhere.

**Theorem (Singer, Schuss, Holcman and Eisenberg, 2006).** Under the hypotheses above, as $a\to0$, uniformly for $x$ at distance from the window bounded below by a fixed positive constant:

$$
u(x)=\frac{|\Omega|}{4aD}\bigl(1+o(1)\bigr).
$$

The leading constant comes from the capacitance $4a$ of a disk in a reflecting plane, through the singular part of the Neumann Green function; the source gives higher-order corrections and elliptic windows.

## Depends on

None.

## Proof depends on

- [Free-space fundamental solution of the negative Laplacian](../../../../Analysis/potential-theory/green-s-identities-and-green-s-functions/free-space-fundamental-solution.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Mixed Dirichlet-Neumann boundary value problem for the mean first passage time.
2. Neumann Green function and its boundary singularity built from the free-space fundamental solution.
3. Reduction to an integral equation on the window (Weber's disk problem).
4. Leading-order asymptotics and uniformity away from the window.

## Sources

- [A. Singer, Z. Schuss, D. Holcman and R. S. Eisenberg, *Narrow escape, Part I*, Journal of Statistical Physics 122(3) (2006), 437-463.](https://doi.org/10.1007/s10955-005-8026-6)
