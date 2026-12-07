# Imaginary eigenvalues at critical frequencies

This page concerns a loop-broken biochemical network. It asks where on the frequency axis the closed-loop Jacobian can have purely imaginary eigenvalues, and relates them to the critical frequencies of the open-loop transfer function.

**Setting.** Consider a parameter-dependent biochemical network $\dot x=F(x,p)$, $x\in\mathbb R^n$, $p\in\mathcal P\subset\mathbb R^m$, with $F$ a smooth vector field. Let $\mathcal M$ be the set of equilibrium–parameter pairs $\xi=(x^*,p)$, that is, pairs with $F(x^*,p)=0$. The set $\mathcal M$ is assumed to be a smooth connected manifold of dimension $m$. A *loop breaking* is a pair $(f,h)$ of a smooth vector field $f(x,u,p)$ with scalar input $u$ and a smooth scalar function $h(x)$ with $F(x,p)=f(x,h(x),p)$. Cutting a feedback circuit turns the system into an open-loop system $\dot x=f(x,u,p)$, $y=h(x)$, and setting $u=y$ recovers it. Linearizing at $\xi$ gives $A(\xi)=\frac{\partial f}{\partial x}(x^*,h(x^*),p)$, $B(\xi)=\frac{\partial f}{\partial u}(x^*,h(x^*),p)$ and $C(\xi)=\frac{\partial h}{\partial x}(x^*)$. The closed-loop Jacobian is $\frac{\partial F}{\partial x}(\xi)=A(\xi)+B(\xi)C(\xi)$, and the open-loop transfer function is

$$G(\xi,s)=C(\xi)(sI-A(\xi))^{-1}B(\xi)=\frac{k(\xi)q(\xi,s)}{r(\xi,s)},$$

where $s\in\mathbb C$, $I$ is the $n\times n$ identity matrix, $k(\xi)$ is real, and $q(\xi,s)$, $r(\xi,s)$ are polynomials in $s$ whose coefficients are real functions of $\xi$. Closed-loop eigenvalues are the eigenvalues of $A(\xi)+B(\xi)C(\xi)$. Write $j$ for the imaginary unit. A *critical frequency* is $\omega_c\in\mathbb R$ with $G(\xi,j\omega_c)\in\mathbb R$. Let $\Omega_c(\xi)$ be their set. Assumption (A1) is: for $\xi\in\mathcal M$, $G(\xi,\cdot)$ has no poles or zeros on the imaginary axis, that is, $k(\xi)q(\xi,j\omega)\neq0$ and $r(\xi,j\omega)\neq0$ for every real $\omega$, and the degrees of $q(\xi,s)$ and $r(\xi,s)$ in $s$ are constant on $\mathcal M$.

**Proposition.** Let $\xi\in\mathcal M$, assume (A1), and let $\omega_c\in\mathbb R$. Then if $j\omega_c$ is a closed-loop eigenvalue then $\omega_c\in\Omega_c(\xi)$.

## Expansion

Closed-loop eigenvalues on the imaginary axis are points where the open-loop frequency response crosses the real value $1$, and $G(\xi,j\omega)$ is real exactly at the critical frequencies.

## Sources

- Steffen Waldherr and Frank Allgöwer, "Searching bifurcations in high-dimensional parameter space via a feedback loop breaking approach", International Journal of Systems Science 40 (2009), 769–782, <https://doi.org/10.1080/00207720902957269>; numbering as in arXiv:0812.0256: Section 2, Proposition 3.
