# The complex Picard operator with parameters is jointly analytic

Let $a\in\mathbb C$, $\rho>0$ and $D_\rho=\{z: |z-a|<\rho\}$. Let $U\subseteq\mathbb C\times\mathbb C\times\mathbb C^p$ be open and let $f:U\to\mathbb C$ be complex differentiable at every point of $U$ as a function of $(z,w,\lambda)$. Let $P\subseteq\mathbb C\times\mathbb C^p$ be open and let $W:D_\rho\times P\to\mathbb C$ be complex differentiable as a function of $(z,v,\lambda)$, with $(\zeta,W(\zeta,v,\lambda),\lambda)\in U$ for every $\zeta\in D_\rho$ and $(v,\lambda)\in P$. Then

$$
K(W)(z,v,\lambda)=v+\int_0^1 f\bigl(a+t(z-a),\,W(a+t(z-a),v,\lambda),\,\lambda\bigr)\,(z-a)\,dt
$$

is complex differentiable on $D_\rho\times P$ as a function of $(z,v,\lambda)$. In particular the Picard iterates of $w'=f(z,w,\lambda)$, $w(a)=v$, started at the constant $v$, are jointly holomorphic in $(z,v,\lambda)$ wherever they are defined.

In the pinned Mathlib, `hasFDerivAt_integral_of_dominated_of_fderiv_le` differentiates the integral in the parameters $(z,v,\lambda)$.

## Depends on

- [Complex Picard operator](complex-picard-operator.md)
- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): complex differentiability in several variables.

## Sources

- G. Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf), AMS GSM 140, author’s preliminary version, §4.1, proof of Theorem 4.2, p. 113 (the Picard iterates are analytic), with the operator of (4.7), p. 112, and (4.10), p. 113.
