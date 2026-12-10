# Properties of the adhesion averaging operator

This page studies the averaging operator that turns the gradient of a cell or tissue density into the adhesion velocity. It asks how this operator acts on Lebesgue spaces of vector fields, and how it behaves as the sensing radius goes to zero.

Let $\Omega\subset\mathbb R^n$ be a bounded smooth domain, $B_r$ the open ball of radius $r$ about $0$ and $|B_r|$ its Lebesgue measure, and let $F_r(\rho)$ be continuous and positive on $[0,r_0]^2$ with $F_0(0)=n+1$. For $p\in[1,\infty]$, $(L^p(\Omega))^n$ is the space of vector fields $w:\Omega\to\mathbb R^n$ whose components are in $L^p(\Omega)$.

**Definition of $\mathcal T_r$.** For each sensing radius $r\in(0,r_0]$, the averaging operator $\mathcal T_r$ (also written $T_r$) is the map that sends a vector field $w$ on $\Omega$, extended by zero outside $\Omega$, to the vector field $\mathcal T_rw$ given at $x\in\Omega$ by

$$\mathcal T_rw(x)=\frac{1}{r\,|B_r|}\int_0^1\!\!\int_{B_r}F_r(|\xi|)\,\frac{\xi}{|\xi|}\big(\xi\cdot w(x+s\xi)\big)\,d\xi\,ds .$$

Let $\|\mathcal T_r\|_{\mathcal L((L^2)^n)}$ be the operator norm of $\mathcal T_r$ as a bounded linear operator on $(L^2(\Omega))^n$.

**Lemma.** $\mathcal T_r$ is a bounded linear operator on $(L^p(\Omega))^n$ for every $p\in[1,\infty]$, and for $p\in[1,\infty]$ with conjugate exponent $p'$ (so $1/p+1/p'=1$) it is symmetric with respect to the $L^p$–$L^{p'}$ pairing: $\int_\Omega\mathcal T_rw_1\cdot w_2\,dx=\int_\Omega w_1\cdot\mathcal T_rw_2\,dx$ for all $w_1\in(L^p(\Omega))^n$ and $w_2\in(L^{p'}(\Omega))^n$; for $p=2$ this is self-adjointness on the Hilbert space $(L^2(\Omega))^n$. Moreover, for $p\in[1,\infty)$ and $w\in(L^p(\Omega))^n$, $\mathcal T_rw\to w$ in $(L^p(\Omega))^n$ as $r\to0$, and $\|\mathcal T_r\|_{\mathcal L((L^2)^n)}\to1$.

## Expansion

The normalisation $F_0(0)=n+1$ makes $\mathcal T_0$ the identity, because $\frac{1}{r|B_r|}\int_{B_r}|\xi|\,\frac{\xi\otimes\xi}{|\xi|^2}\,d\xi=\frac{1}{n+1}I$.

## Sources

- M. Eckardt, K. J. Painter, C. Surulescu, A. Zhigun, "Nonlocal and local models for taxis in cell migration: a rigorous limit procedure", J. Math. Biol. 81 (2020), Section 3.1, Lemma 3.5, <https://doi.org/10.1007/s00285-020-01536-4>, PMCID PMC7716906.
