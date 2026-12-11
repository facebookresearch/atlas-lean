# Canonical symplectic structure and Hamilton vector fields on $T^*X$

For a smooth $n$-dimensional manifold $X$ ($n \ge 1$) with cotangent bundle $\pi \colon T^*X \to X$, the tautological Liouville $1$-form $\alpha$ and its exterior derivative $\omega = d\alpha$ equip $T^*X$ with an intrinsic exact symplectic structure, Poisson bracket, and Hamilton vector fields.

In canonical local coordinates $(x_1, \dots, x_n, \xi_1, \dots, \xi_n)$ on $T^*X$ induced by local coordinates $x$ on $X$ (identifying $\sum_j \xi_j\,dx_j \in T^*_x X$), the tautological $1$-form $\alpha$ is defined invariantly by $\alpha_\rho(v) = \rho(d\pi_\rho(v))$ for $\rho \in T^*X$ and $v \in T_\rho(T^*X)$, giving

$$
\alpha = \sum_{j=1}^n \xi_j\,dx_j, \qquad \omega = d\alpha = \sum_{j=1}^n d\xi_j \wedge dx_j.
$$

For every $f \in C^\infty(T^*X; \mathbb{R})$, its Hamilton vector field $H_f$ is uniquely determined by $\iota_{H_f} \omega = -df$, which reads in canonical coordinates as

$$
H_f = \sum_{j=1}^n \left( \frac{\partial f}{\partial \xi_j} \frac{\partial}{\partial x_j} - \frac{\partial f}{\partial x_j} \frac{\partial}{\partial \xi_j} \right).
$$

The canonical Poisson bracket of $f, g \in C^\infty(T^*X)$ is

$$
\{f, g\} = H_f(g) = \omega(H_f, H_g) = \sum_{j=1}^n (\partial_{\xi_j} f \, \partial_{x_j} g - \partial_{x_j} f \, \partial_{\xi_j} g).
$$

Integral curves $(x(t), \xi(t))$ of $H_f$ satisfy Hamilton's equations $\dot{x}_j = \partial_{\xi_j} f$, $\dot{\xi}_j = -\partial_{x_j} f$, preserve $f$ and $\omega$, and are homogeneous if $f$ is positively homogeneous of degree $1$ in $\xi$.

## Depends on

- [Symplectic 2-form fields](../../../Geometry/differential-geometry/differentiable-manifolds/symplectic-and-contact-geometry/darboux-s-theorem/is-symplectic-on.md)
- [Standard Poisson bracket on $\mathbb{R}^{2n}$](../../../Geometry/differential-geometry/differentiable-manifolds/symplectic-and-contact-geometry/liouville-arnold-theorem/poisson-bracket.md)

## Proof depends on

- [Symplectic 2-form fields](../../../Geometry/differential-geometry/differentiable-manifolds/symplectic-and-contact-geometry/darboux-s-theorem/is-symplectic-on.md)
- [Standard Poisson bracket on $\mathbb{R}^{2n}$](../../../Geometry/differential-geometry/differentiable-manifolds/symplectic-and-contact-geometry/liouville-arnold-theorem/poisson-bracket.md)

## Sources

- Lars Hörmander, *The Analysis of Linear Partial Differential Operators III: Pseudo-Differential Operators*, Classics in Mathematics, Springer, 2007, Section 21.1, [DOI: 10.1007/978-3-540-49938-1](https://doi.org/10.1007/978-3-540-49938-1).
- Alain Grigis and Johannes Sjöstrand, *Microlocal Analysis for Differential Operators: An Introduction*, LMS Lecture Note Series 196, Cambridge University Press, 1994, Chapter 9, [DOI: 10.1017/cbo9780511721441](https://doi.org/10.1017/cbo9780511721441).
