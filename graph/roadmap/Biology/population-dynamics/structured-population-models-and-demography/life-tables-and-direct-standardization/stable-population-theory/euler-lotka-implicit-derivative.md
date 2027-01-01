# Implicit differentiation of the Euler–Lotka root

Let $r,s\in\mathbb R$, fix an age $x\ge 0$, and let $\theta$ vary in an open interval $I$ containing zero. For each $\theta\in I$, let $l_\theta$ and $m_\theta$ be real-valued measurable functions on $[0,\infty)$ representing survivorship and the maternity rate per surviving individual. Maternity consists of the density $m_\theta(a)\,da$ and a point mass of size $q(\theta)$ at age $x$, with $q(0)=0$. Assume $q$ and $\theta\mapsto l_\theta(x)$ are continuously differentiable on $I$. For almost every age $a$, assume $l_\theta(a)$ and $m_\theta(a)$ are continuously differentiable in $\theta$ on $I$. Write $g_\theta(a)=l_\theta(a)m_\theta(a)$. Assume that for some $\varepsilon>0$ and some nonnegative measurable $G$, the bound $|g_\theta(a)|+|\partial_\theta g_\theta(a)|\le G(a)$ holds for all $\theta\in I$ outside a common null set of ages, and that $\int_0^\infty (1+a)e^{-(r-\varepsilon)a}G(a)\,da<\infty$.

Define the Euler–Lotka residual for $s$ near $r$ by

$$F(s,\theta)=\int_0^\infty e^{-sa}l_\theta(a)m_\theta(a)\,da+q(\theta)e^{-sx}l_\theta(x)-1.$$

Suppose $F(r,0)=0$ and $\bar A=\int_0^\infty a e^{-ra}l_0(a)m_0(a)\,da>0$. Then $F(s,\theta)=0$ determines a locally unique continuously differentiable branch $s=r(\theta)$ with $r(0)=r$. Writing $\dot l_0(a)$ and $\dot m_0(a)$ for the respective derivatives at $\theta=0$, its derivative is

$$r'(0)=\frac{1}{\bar A}\left[\int_0^\infty e^{-ra}\bigl(m_0(a)\dot l_0(a)+l_0(a)\dot m_0(a)\bigr)\,da+q'(0)e^{-rx}l_0(x)\right].$$

The derivative of the residual with respect to $s$ at $(r,0)$ is $-\bar A$, since the point mass vanishes at baseline.

## Depends on

None.

## Proof depends on

None.

## Sources

- H. Caswell, Sensitivity Analysis: Matrix Methods in Demography and Ecology, Springer (2019), doi:10.1007/978-3-030-10534-1, Sec. 3.2, eq. (3.6), p. 32, and eqs. (3.9)–(3.11), p. 33; Sec. 3.2.2, eq. (3.24), p. 35.
