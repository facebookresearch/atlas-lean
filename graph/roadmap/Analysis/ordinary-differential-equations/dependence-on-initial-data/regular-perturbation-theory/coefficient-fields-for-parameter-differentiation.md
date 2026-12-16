# Coefficient fields for repeated parameter differentiation

Given $f(t,z,\varepsilon)$ of class $C^k$ with state $z\in\mathbb R^n$ and scalar parameter $\varepsilon$, put $F_0(t,z_0,\varepsilon)=f(t,z_0,\varepsilon)$. For $0\le j<k$ define a field on $j+2$ state vectors by

$$
F_{j+1}(t,z_0,\ldots,z_{j+1},\varepsilon)
=\partial_\varepsilon F_j(t,z_0,\ldots,z_j,\varepsilon)
 +\sum_{i=0}^j D_{z_i}F_j(t,z_0,\ldots,z_j,\varepsilon)\,z_{i+1}.
$$

In the partial derivatives, the time and all arguments other than the differentiated one are held fixed.

## Depends on

- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Continuous differentiability on a set](../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=61), AMS Graduate Studies in Mathematics 140, author's preliminary version, §2.5, p. 50, recursive definition (2.62) in Theorem 2.12.
