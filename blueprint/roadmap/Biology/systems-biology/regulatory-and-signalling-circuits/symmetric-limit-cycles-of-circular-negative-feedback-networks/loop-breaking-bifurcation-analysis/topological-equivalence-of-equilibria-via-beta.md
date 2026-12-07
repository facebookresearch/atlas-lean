# Topological equivalence of equilibria via beta

This page concerns two hyperbolic equilibrium–parameter pairs of a loop-broken network. It asks when their Jacobians have the same numbers of stable and unstable eigenvalues, using the open-loop transfer function at its critical frequencies.

**Setting.** Consider a parameter-dependent biochemical network $\dot x=F(x,p)$, $x\in\mathbb R^n$, $p\in\mathcal P\subset\mathbb R^m$, with $F$ a smooth vector field. Let $\mathcal M$ be the set of equilibrium–parameter pairs $\xi=(x^*,p)$, that is, pairs with $F(x^*,p)=0$. The set $\mathcal M$ is assumed to be a smooth connected manifold of dimension $m$. A *loop breaking* is a pair $(f,h)$ of a smooth vector field $f(x,u,p)$ with scalar input $u$ and a smooth scalar function $h(x)$ with $F(x,p)=f(x,h(x),p)$. Cutting a feedback circuit turns the system into an open-loop system $\dot x=f(x,u,p)$, $y=h(x)$, and setting $u=y$ recovers it. Linearizing at $\xi$ gives $A(\xi)=\frac{\partial f}{\partial x}(x^*,h(x^*),p)$, $B(\xi)=\frac{\partial f}{\partial u}(x^*,h(x^*),p)$ and $C(\xi)=\frac{\partial h}{\partial x}(x^*)$. The Jacobian of the network at $\xi$ is the closed-loop Jacobian $\frac{\partial F}{\partial x}(\xi)=A(\xi)+B(\xi)C(\xi)$, and the open-loop transfer function is

$$G(\xi,s)=C(\xi)(sI-A(\xi))^{-1}B(\xi)=\frac{k(\xi)q(\xi,s)}{r(\xi,s)},$$

where $s\in\mathbb C$, $I$ is the $n\times n$ identity matrix, $k(\xi)$ is real, and $q(\xi,s)$, $r(\xi,s)$ are polynomials in $s$ whose coefficients are real functions of $\xi$. Write $j$ for the imaginary unit. A *critical frequency* is $\omega_c\in\mathbb R$ with $G(\xi,j\omega_c)\in\mathbb R$. Let $\Omega_c(\xi)$ be their set. Assumption (A1) is: for $\xi\in\mathcal M$, $G(\xi,\cdot)$ has no poles or zeros on the imaginary axis, that is, $k(\xi)q(\xi,j\omega)\neq0$ and $r(\xi,j\omega)\neq0$ for every real $\omega$, and the degrees of $q(\xi,s)$ and $r(\xi,s)$ in $s$ are constant on $\mathcal M$. Let $p_+$ ($p_-$) be the number of poles and $z_+$ ($z_-$) the number of zeros of $G(\xi,\cdot)$ in the right (left) half-plane. Then $\alpha=|p_+-p_-+z_--z_+|$ is constant on $\mathcal M$ under (A1). Let $\tilde\alpha=\alpha$ if $\alpha$ is odd and $\tilde\alpha=\alpha-1$ if $\alpha$ is even. The set $\Omega_c(\xi)$ is *minimal* if it has exactly $\tilde\alpha$ elements. A pair $\xi$ is *hyperbolic* if $\frac{\partial F}{\partial x}(\xi)$ has no eigenvalue on the imaginary axis. Its stable (unstable) eigenvalues are those in the left (right) half-plane. Let $\beta(\xi)=\#\{\omega_c\in\Omega_c(\xi):G(\xi,j\omega_c)>1\}$ be the number of critical frequencies at which the real value $G(\xi,j\omega_c)$ exceeds $1$.

**Theorem.** Let $\xi_1,\xi_2\in\mathcal M$. Under (A1), two hyperbolic pairs $\xi_1,\xi_2$ with minimal $\Omega_c$ have Jacobians with the same numbers of stable and unstable eigenvalues iff $\beta(\xi_1)=\beta(\xi_2)$.

## Expansion

This is a Nyquist-type argument: closed-loop eigenvalues on the imaginary axis are points where the open-loop frequency response crosses the real value $1$. Since $G(\xi,j\omega)$ is real exactly at the critical frequencies, the stability type of the equilibrium is encoded by how many of the real values $G(\xi,j\omega_c)$ exceed one.

## Sources

- Steffen Waldherr and Frank Allgöwer, "Searching bifurcations in high-dimensional parameter space via a feedback loop breaking approach", International Journal of Systems Science 40 (2009), 769–782, <https://doi.org/10.1080/00207720902957269>; numbering as in arXiv:0812.0256: Section 3, Theorem 1.
