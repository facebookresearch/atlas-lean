# Conductivity from a single Poisson temperature field

In a bounded smooth domain $\Omega\subset\mathbb R^d$, assume a steady source-heating model: flux is $-a\nabla u$ and its divergence equals the prescribed power density $f$. The temperature $u$ is measured throughout the domain; the scalar conductivity $a$ is not measured, even on the boundary. Assume $u$ is smooth on a neighborhood of $\overline\Omega$, $u=0$ on $\partial\Omega$, $\partial_\nu u<0$ there for the outward normal $\nu$, and $f\in C(\overline\Omega)$ with $f\ge f_0>0$. We seek $a\in C(\overline\Omega)$ strictly positive everywhere with

$$-\operatorname{div}(a\nabla u)=f\quad\text{in distributions on }\Omega.$$

Let $\Phi_t(x)$ solve $\dot x=\nabla u(x)$ for $t\ge0$, and let $J_t(x)=\exp(\int_0^t\Delta u(\Phi_s x)\,ds)$. The following are equivalent:

1. Such a conductivity exists.
2. For some finite $T>0$, $q=\max_{\overline\Omega}J_T<1$.
3. At **every** critical point $x$ of $u$ in $\overline\Omega$ one has $\Delta u(x)<0$.

No isolation, nondegeneracy or enumeration of the critical points is required. When these conditions hold the conductivity is unique and is given by the uniformly convergent integral

$$a(x)=\int_0^\infty f(\Phi_t x)J_t(x)\,dt.$$

At a critical point it equals $-f(x)/\Delta u(x)$. For any $T$ from condition 2, put $B_T=\max_{0\le t\le T,\,x\in\overline\Omega}J_t(x)$. Stopping at $NT$ gives uniform error at most $T\|f\|_\infty B_T q^N/(1-q)$.

**Residual certificate.** Suppose $b\in C(\overline\Omega)$ is any trial conductivity and $g=-\operatorname{div}(b\nabla u)$ is represented by a continuous function on the closure. On realizable data,

$$\left\|b/a-1\right\|_\infty\le\left\|(g-f)/f\right\|_\infty.$$

The constant one is sharp. For a second temperature $v\in C^2(\overline\Omega)$, conductivity $b\in C^1(\overline\Omega)$ and source $f_v=-\operatorname{div}(b\nabla v)$, this yields

$$\left\|b/a-1\right\|_\infty\le\frac{\|f_v-f\|_\infty+\|b\|_\infty\|\Delta(v-u)\|_\infty+\|\nabla b\|_\infty\|\nabla(v-u)\|_\infty}{f_0}.$$

This controls reconstruction by $C^2$ temperature errors with the displayed coefficient bounds; it is not a $C^1$ stability assertion. Even for fixed source one on a ball and smooth conductivities between one and two, $C^1$ convergence of the temperatures need not recover the conductivity at the center if no common bound on conductivity derivatives is imposed.

## Depends on

- [Weak solution of a divergence-form elliptic equation](../is-weak-solution-on.md)
- [Global existence and uniqueness for globally Lipschitz ODEs](../../../../ordinary-differential-equations/existence-and-uniqueness-of-solutions/maximal-solutions-and-global-existence/ode-global-exists-of-global-lipschitz.md)

## Proof depends on

- [Picard–Lindelöf theorem with an explicit existence interval](../../../../ordinary-differential-equations/existence-and-uniqueness-of-solutions/picard-iteration/picard-lindelof-theorem.md)
- [Gronwall inequality in integral form](../../../../ordinary-differential-equations/existence-and-uniqueness-of-solutions/gronwall-inequality/gronwall-inequality-integral-form.md)
- [Differentiability in the initial point](../../../../ordinary-differential-equations/dependence-on-initial-data/has-fderiv-at-solutions-initial.md)
- [The derivative solves the variational equation](../../../../ordinary-differential-equations/dependence-on-initial-data/has-deriv-at-fderiv-solutions-apply.md)
- [Liouville's formula for the principal matrix solution](../../../../ordinary-differential-equations/linear-systems-and-fundamental-matrices/fundamental-matrix-liouville-det.md)
- [Change of variables on an injective differentiable image](../../../../real-functions/multivariable-calculus/integration-in-several-variables/change-of-variables-on-an-injective-differentiable-image.md)
- [Fundamental theorem of calculus for absolutely continuous functions](../../../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md)

## Related topics

- [Weak solvability of the isotropic conductivity Dirichlet problem](../../elliptic-rigidity-extrema-and-inverse-problems/inverse-conductivity-problem/conductivity-equation-dirichlet-problem.md): this is the forward, source-free Dirichlet problem with given conductivity; the inverse data here specify one internal temperature and a positive source.

## Expansion

A good expansion links these prerequisites:

- Forward invariance: the forward flow of a smooth field pointing strictly inward on the boundary of a bounded smooth domain keeps $\overline\Omega$, and enters $\Omega$ at once.
- The weak transport identity: for continuous $b,g$, $-\operatorname{div}(b\nabla u)=g$ in distributions on $\Omega$ exactly when $b(\Phi_tx)J_t(x)=b(x)-\int_0^tg(\Phi_sx)J_s(x)\,ds$ for $t\ge0$ and $x\in\overline\Omega$ (the method of characteristics in weak form; Ivrii, §2.1.4, (2.1.6)–(2.1.7), printed p. 29, treats the elementary case in two independent variables).
- Weak solutions may be tested against continuously differentiable compactly supported functions, by mollification.
- The bound on the time a gradient-flow orbit spends where $|\nabla u|\ge m>0$, by the oscillation of $u$ divided by $m^2$.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=28), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §1.4.2, Example 1.4.5, (1.4.10)–(1.4.11), printed pp. 18–19, for conductive flux and source-free heat balance. Positive internal heating is a model assumption here.

The main result is derived here.
