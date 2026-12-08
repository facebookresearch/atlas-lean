# Adhesion velocity equals averaged gradient

This page asks how the nonlocal adhesion velocity of a function on a bounded domain relates to the gradient of that function. It looks at points whose sensing ball stays inside the domain.

Let $\Omega\subset\mathbb R^n$ be a bounded smooth domain, $B_r$ the open ball of radius $r$ about $0$ and $|B_r|$ its Lebesgue measure, $\Omega_r=\{x\in\Omega:\operatorname{dist}(x,\partial\Omega)>r\}$, and let $F_r(\rho)$ be continuous and positive on $[0,r_0]^2$ with $F_0(0)=n+1$. Let $W^{1,1}(\Omega)$ be the Sobolev space of integrable functions on $\Omega$ with integrable weak first derivatives, and let $\nabla u$ be the weak gradient of $u$. Extending functions by zero outside $\Omega$, the adhesion velocity of $u$ is

$$\mathcal A_ru(x)=\frac{1}{r\,|B_r|}\int_{B_r}u(x+\xi)\,F_r(|\xi|)\,\frac{\xi}{|\xi|}\,d\xi,$$

and the averaging operator on vector fields $w$ is

$$\mathcal T_rw(x)=\frac{1}{r\,|B_r|}\int_0^1\!\!\int_{B_r}F_r(|\xi|)\,\frac{\xi}{|\xi|}\big(\xi\cdot w(x+s\xi)\big)\,d\xi\,ds .$$

**Lemma.** In this setting, for $u\in W^{1,1}(\Omega)$ and $r\in(0,r_0]$, $\mathcal A_ru=\mathcal T_r(\nabla u)$ almost everywhere in $\Omega_r$.

## Expansion

By symmetry $\int_{B_r}F_r(|\xi|)\xi/|\xi|\,d\xi=0$, so $u(x)$ may be subtracted inside $\mathcal A_r$, and $u(x+\xi)-u(x)=\int_0^1\nabla u(x+s\xi)\cdot\xi\,ds$ gives the representation when the ball stays inside $\Omega$. Averaging $\nabla u$ instead of $u$ matters at the boundary: for $u\equiv1$ on $(-1,1)$ and $F_r\equiv2$, $\mathcal A_ru$ has $L^1$ norm $1$ concentrated in the layer $\Omega\setminus\Omega_r$, so it converges to $u'=0$ in measure but not in $L^1$, while $\mathcal T_r(u')\equiv0$.

## Sources

- M. Eckardt, K. J. Painter, C. Surulescu, A. Zhigun, "Nonlocal and local models for taxis in cell migration: a rigorous limit procedure", J. Math. Biol. 81 (2020), Section 3, Lemma 3.1, <https://doi.org/10.1007/s00285-020-01536-4>, PMCID PMC7716906.
