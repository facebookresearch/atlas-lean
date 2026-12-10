# Existence of marginally stable equilibria

This page concerns the search for equilibrium–parameter pairs of a loop-broken network at which the Jacobian has an eigenvalue on the imaginary axis. It asks when such a marginally stable pair exists, in terms of the open-loop transfer function.

**Setting.** Consider a parameter-dependent biochemical network $\dot x=F(x,p)$, $x\in\mathbb R^n$, $p\in\mathcal P\subset\mathbb R^m$, with $F$ a smooth vector field. Let $\mathcal M$ be the set of equilibrium–parameter pairs $\xi=(x^*,p)$, that is, pairs with $F(x^*,p)=0$. The set $\mathcal M$ is assumed to be a smooth connected manifold of dimension $m$. A *loop breaking* is a pair $(f,h)$ of a smooth vector field $f(x,u,p)$ with scalar input $u$ and a smooth scalar function $h(x)$ with $F(x,p)=f(x,h(x),p)$. Cutting a feedback circuit turns the system into an open-loop system $\dot x=f(x,u,p)$, $y=h(x)$, and setting $u=y$ recovers it. Linearizing at $\xi$ gives $A(\xi)=\frac{\partial f}{\partial x}(x^*,h(x^*),p)$, $B(\xi)=\frac{\partial f}{\partial u}(x^*,h(x^*),p)$ and $C(\xi)=\frac{\partial h}{\partial x}(x^*)$. The Jacobian of the network at $\xi$ is the closed-loop Jacobian $\frac{\partial F}{\partial x}(\xi)=A(\xi)+B(\xi)C(\xi)$, and the open-loop transfer function is

$$G(\xi,s)=C(\xi)(sI-A(\xi))^{-1}B(\xi)=\frac{k(\xi)q(\xi,s)}{r(\xi,s)},$$

where $s\in\mathbb C$, $I$ is the $n\times n$ identity matrix, $k(\xi)$ is real, and $q(\xi,s)$, $r(\xi,s)$ are polynomials in $s$ whose coefficients are real functions of $\xi$. Write $j$ for the imaginary unit. A *critical frequency* is $\omega_c\in\mathbb R$ with $G(\xi,j\omega_c)\in\mathbb R$. Let $\Omega_c(\xi)$ be their set. Assumption (A1) is: for $\xi\in\mathcal M$, $G(\xi,\cdot)$ has no poles or zeros on the imaginary axis, that is, $k(\xi)q(\xi,j\omega)\neq0$ and $r(\xi,j\omega)\neq0$ for every real $\omega$, and the degrees of $q(\xi,s)$ and $r(\xi,s)$ in $s$ are constant on $\mathcal M$. Let $p_+$ ($p_-$) be the number of poles and $z_+$ ($z_-$) the number of zeros of $G(\xi,\cdot)$ in the right (left) half-plane. Then $\alpha=|p_+-p_-+z_--z_+|$ is constant on $\mathcal M$ under (A1). Let $\tilde\alpha=\alpha$ if $\alpha$ is odd and $\tilde\alpha=\alpha-1$ if $\alpha$ is even. The set $\Omega_c(\xi)$ is *minimal* if it has exactly $\tilde\alpha$ elements. Assumption (A2) is: $\Omega_c(\xi)$ is minimal for every $\xi\in\mathcal M$. Under (A2) the critical frequencies are labelled consistently as $\Omega_c(\xi)=\{\omega^1_c(\xi),\dots,\omega^{\tilde\alpha}_c(\xi)\}$, with each $\omega^i_c$ a continuous function of $\xi$.

**Theorem.** Under (A1) and (A2), there is $\xi_c\in\mathcal M$ whose Jacobian has an eigenvalue on the imaginary axis iff there are $\xi_1,\xi_2\in\mathcal M$ and an index $i\le\tilde\alpha$ with

$$G(\xi_1,j\omega^i_c(\xi_1))\le1\le G(\xi_2,j\omega^i_c(\xi_2)).$$

A crossing at the zero critical frequency generically gives a saddle-node bifurcation, and one at a nonzero critical frequency a Hopf bifurcation.

## Expansion

By continuity along a path in $\mathcal M$, a sign change of $G(\xi,j\omega^i_c(\xi))-1$ forces a crossing. This turns the search for bifurcations in a high-dimensional parameter space into a scalar optimization: maximize or minimize $G(\xi,j\omega^i_c(\xi))$ over sampled parameters to bracket the value $1$, then refine. Applied to a MAPK cascade with negative feedback, the method locates Hopf bifurcations giving sustained oscillations.

## Sources

- Steffen Waldherr and Frank Allgöwer, "Searching bifurcations in high-dimensional parameter space via a feedback loop breaking approach", International Journal of Systems Science 40 (2009), 769–782, <https://doi.org/10.1080/00207720902957269>; numbering as in arXiv:0812.0256: Section 3, Theorem 2.
