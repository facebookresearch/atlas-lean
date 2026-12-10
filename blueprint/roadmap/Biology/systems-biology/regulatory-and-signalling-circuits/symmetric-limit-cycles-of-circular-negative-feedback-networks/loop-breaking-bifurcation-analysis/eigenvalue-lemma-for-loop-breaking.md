# Eigenvalue lemma for loop breaking

This page concerns a biochemical network written as a feedback loop by cutting one circuit. It asks how the eigenvalues of the closed-loop Jacobian can be read off from the transfer function of the open-loop system.

**Setting.** Consider a parameter-dependent biochemical network $\dot x=F(x,p)$, $x\in\mathbb R^n$, $p\in\mathcal P\subset\mathbb R^m$, with $F$ a smooth vector field. Let $\xi=(x^*,p)$ be an equilibrium–parameter pair, that is, a pair with $F(x^*,p)=0$. A *loop breaking* is a pair $(f,h)$ of a smooth vector field $f(x,u,p)$ with scalar input $u$ and a smooth scalar function $h(x)$ with $F(x,p)=f(x,h(x),p)$. Cutting a feedback circuit turns the system into an open-loop system $\dot x=f(x,u,p)$, $y=h(x)$, and setting $u=y$ recovers it. Linearizing at $\xi$ gives $A(\xi)=\frac{\partial f}{\partial x}(x^*,h(x^*),p)$, $B(\xi)=\frac{\partial f}{\partial u}(x^*,h(x^*),p)$ and $C(\xi)=\frac{\partial h}{\partial x}(x^*)$. The closed-loop Jacobian is $\frac{\partial F}{\partial x}(\xi)=A(\xi)+B(\xi)C(\xi)$, and the open-loop transfer function is

$$G(\xi,s)=C(\xi)(sI-A(\xi))^{-1}B(\xi),$$

where $s\in\mathbb C$ and $I$ is the $n\times n$ identity matrix. Open-loop eigenvalues are the eigenvalues of $A(\xi)$, and closed-loop eigenvalues are those of $A(\xi)+B(\xi)C(\xi)$.

**Lemma.** A point $s_0$ that is not an open-loop eigenvalue is a closed-loop eigenvalue iff $G(\xi,s_0)=1$.

## Expansion

Closed-loop eigenvalues on the imaginary axis are points where the open-loop frequency response crosses the real value $1$.

## Sources

- Steffen Waldherr and Frank Allgöwer, "Searching bifurcations in high-dimensional parameter space via a feedback loop breaking approach", International Journal of Systems Science 40 (2009), 769–782, <https://doi.org/10.1080/00207720902957269>; numbering as in arXiv:0812.0256: Section 2, Lemma (eigenvalues), condition (i).
