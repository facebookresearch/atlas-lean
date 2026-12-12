# Born-Green-Yvon Hierarchy for Equilibrium Distribution Functions

The equilibrium $n$-particle densities of a classical fluid satisfy an exact hierarchy in which the gradient of $\rho_n$ is determined by $\rho_n$ and $\rho_{n+1}$; closing it with the Kirkwood superposition approximation gives the Born-Green equation.

Let $d\ge1$, $\beta>0$, $N\ge2$, and let $\phi\in C^1(\mathbb{R}^d)$ be even with $\nabla\phi$ bounded, and $V\in C^1(\mathbb{R}^d)$ with $\int e^{-\beta V}<\infty$ and $\int|\nabla V|e^{-\beta V}<\infty$. The canonical Gibbs density is $P(\mathbf x_1,\dots,\mathbf x_N)\propto\exp\bigl(-\beta\sum_iV(\mathbf x_i)-\beta\sum_{i<j}\phi(\mathbf x_i-\mathbf x_j)\bigr)$ on $(\mathbb{R}^d)^N$, and for $1\le n\le N$

$$
\rho_n(\mathbf x_1,\dots,\mathbf x_n)=\frac{N!}{(N-n)!}\int P\,d\mathbf x_{n+1}\cdots d\mathbf x_N ,\qquad \rho_{N+1}:=0 .
$$

**Theorem.** For every $1\le n\le N$ and every $(\mathbf x_1,\dots,\mathbf x_n)$,

$$
k_BT\,\nabla_1\rho_n=-\Bigl(\nabla V(\mathbf x_1)+\sum_{j=2}^n\nabla\phi(\mathbf x_1-\mathbf x_j)\Bigr)\rho_n-\int_{\mathbb{R}^d}\nabla\phi(\mathbf x_1-\mathbf x_{n+1})\,\rho_{n+1}\,d\mathbf x_{n+1}.
$$

In particular, for a homogeneous fluid ($V$ removed in the thermodynamic limit) with pair correlation $g$ and triplet density $\rho^3g_3$, if $g_3(\mathbf x_1,\mathbf x_2,\mathbf x_3)=g(r_{12})g(r_{13})g(r_{23})$ (Kirkwood superposition) and the integrals converge absolutely, then the $n=2$ equation becomes the Born-Green equation

$$
k_BT\,\nabla_1\ln g(r_{12})=-\nabla_1\phi(r_{12})-\rho\int\nabla_1\phi(r_{13})\,g(r_{13})\bigl(g(r_{23})-1\bigr)\,d\mathbf x_3 .
$$

## Context

The hierarchy is the equilibrium counterpart of the BBGKY kinetic hierarchy and was one of the first routes to a quantitative theory of liquid structure. Its first member expresses mechanical force balance and underlies sum rules for interfaces and walls.

## Depends on

None.

## Proof depends on

None.

## Expansion

Differentiate $P$ in $\mathbf x_1$, which gives $-\beta\nabla_1U\,P$, and integrate over $\mathbf x_{n+1},\dots,\mathbf x_N$; the bounded gradients justify differentiating under the integral. Terms with $j\le n$ factor out of the integral, while the $N-n$ identical terms with $j>n$ combine, using $(N-n)\cdot\frac{N!}{(N-n)!}=\frac{N!}{(N-n-1)!}$, into the integral against $\rho_{n+1}$. For the Born-Green equation, substitute the superposition form, divide by $\rho^2g(r_{12})$, and subtract the term $\rho\int\nabla\phi(r_{13})g(r_{13})\,d\mathbf x_3$, which vanishes by isotropy. Prerequisites include differentiation under the integral for Gibbs densities, the combinatorial normalization of reduced densities, and the thermodynamic-limit passage for the homogeneous statement.

## Sources

- [M. Born and H. S. Green, A general kinetic theory of liquids. I. The molecular distribution functions, Proc. R. Soc. Lond. A 188 (1946) 10-18](https://doi.org/10.1098/rspa.1946.0093)
