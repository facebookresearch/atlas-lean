# Exactness of Rys Quadrature for Gaussian Integrals

An electron-repulsion integral over Cartesian Gaussians of total angular momentum $L$ equals $\int_0^1\mathcal P(t^2)e^{-Tt^2}dt$ with $\mathcal P$ a polynomial of degree at most $L$ in $t^2$, so Gauss quadrature with $\lfloor L/2\rfloor+1$ Rys roots evaluates it exactly.

Use the notation of the Obara-Saika setting: primitive Cartesian Gaussians $\varphi_{\mathbf a},\varphi_{\mathbf b},\varphi_{\mathbf c},\varphi_{\mathbf d}$ with positive exponents, $T=\rho|P-Q|^2\ge0$, and total angular momentum $L=|\mathbf a|+|\mathbf b|+|\mathbf c|+|\mathbf d|$. Then there is a real polynomial $\mathcal P$ of degree at most $L$, whose coefficients depend on the exponents and centers, such that

$$
(\mathbf{ab}|\mathbf{cd})=\int_0^1\mathcal P(t^2)\,e^{-Tt^2}\,dt .
$$

For $T\ge0$ and $n\ge1$ let $0<x_1<\dots<x_n<1$ be the zeros of the degree-$n$ orthogonal polynomial for the positive weight $w_T(x)=\frac12x^{-1/2}e^{-Tx}$ on $(0,1)$ (equivalently, $t_\alpha=\sqrt{x_\alpha}$ are the positive roots of the Rys polynomial of degree $2n$, orthogonal on $[0,1]$ for the weight $e^{-Tt^2}$), with Gauss weights $w_1,\dots,w_n>0$. Then

$$
\int_0^1Q(t^2)\,e^{-Tt^2}\,dt=\sum_{\alpha=1}^{n}w_\alpha\,Q(x_\alpha)\quad\text{for every polynomial }Q\text{ with }\deg Q\le2n-1 .
$$

In particular, with $n=\lfloor L/2\rfloor+1$ one has $2n-1\ge L$, and $(\mathbf{ab}|\mathbf{cd})=\sum_{\alpha=1}^{n}w_\alpha\,\mathcal P(x_\alpha)$ exactly.

## Context

Rys quadrature evaluates electron-repulsion integrals with a number of nodes growing only linearly in angular momentum, and it factorizes the six-dimensional integral into products of one-dimensional pieces at each node. It is a core algorithm of Gaussian integral codes.

## Depends on

None.

## Proof depends on

- [Obara-Saika Vertical Recurrence Relation](obara-saika-recurrence.md)

## Expansion

By the Obara-Saika recurrences, $(\mathbf{ab}|\mathbf{cd})$ is a finite linear combination of the auxiliary integrals $(\mathbf{00}|\mathbf{00})^{(m)}$ with $0\le m\le L$, since each unit of angular momentum raises $m$ by at most one, and each of these is a constant times $F_m(T)=\int_0^1t^{2m}e^{-Tt^2}dt$; collecting terms gives $\mathcal P$. The substitution $x=t^2$ turns the integral into $\int_0^1\mathcal P(x)w_T(x)\,dx$ with a positive integrable weight, so the classical theorem on Gauss quadrature (exactness for degree at most $2n-1$, real simple nodes in $(0,1)$, positive weights) applies. Prerequisites are the Obara-Saika $m$-range bound, the theory of orthogonal polynomials for a positive weight on a bounded interval, and Gauss quadrature exactness.

## Sources

- M. Dupuis, J. Rys and H. F. King, Evaluation of molecular integrals over Gaussian basis functions, J. Chem. Phys. 65 (1976) 111-116. [doi:10.1063/1.432807](https://doi.org/10.1063/1.432807)
