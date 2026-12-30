# Adhesion velocity equals averaged gradient

This page asks how the nonlocal adhesion velocity of a function on a bounded domain relates to the gradient of that function. It looks at points whose sensing ball stays inside the domain.

Let $\Omega\subset\mathbb R^n$ be a bounded smooth domain, $B_r$ the open ball of radius $r$ about $0$ and $|B_r|$ its Lebesgue measure, $\Omega_r=\{x\in\Omega:\operatorname{dist}(x,\partial\Omega)>r\}$, and let $F_r(\rho)$ be continuous and positive on $[0,r_0]^2$ with $F_0(0)=n+1$. Let $W^{1,1}(\Omega)$ be the Sobolev space of integrable functions on $\Omega$ with integrable weak first derivatives, and let $\nabla u$ be the weak gradient of $u$. Extending functions by zero outside $\Omega$, the adhesion velocity of $u$ is

$$\mathcal A_ru(x)=\frac{1}{r\,|B_r|}\int_{B_r}u(x+\xi)\,F_r(|\xi|)\,\frac{\xi}{|\xi|}\,d\xi,$$

and the averaging operator on vector fields $w$ is

$$\mathcal T_rw(x)=\frac{1}{r\,|B_r|}\int_0^1\!\!\int_{B_r}F_r(|\xi|)\,\frac{\xi}{|\xi|}\big(\xi\cdot w(x+s\xi)\big)\,d\xi\,ds .$$

**Lemma.** In this setting, for $u\in W^{1,1}(\Omega)$ and $r\in(0,r_0]$, $\mathcal A_ru=\mathcal T_r(\nabla u)$ almost everywhere in $\Omega_r$.

## Remarks

The source's claims beyond the statement above. Near the boundary the two sides can differ: in a one-dimensional example the adhesion velocity, extended into the boundary layer $\Omega\setminus\Omega_r$, converges in measure but not in $L^p$ (Section 3, Example 3.3).

## Sources

- M. Eckardt, K. J. Painter, C. Surulescu, A. Zhigun, "Nonlocal and local models for taxis in cell migration: a rigorous limit procedure", J. Math. Biol. 81 (2020), Section 1, Eq. (1.2) (adhesion velocity), Section 3, Lemma 3.1 and Example 3.3, <https://doi.org/10.1007/s00285-020-01536-4>, PMCID PMC7716906.
