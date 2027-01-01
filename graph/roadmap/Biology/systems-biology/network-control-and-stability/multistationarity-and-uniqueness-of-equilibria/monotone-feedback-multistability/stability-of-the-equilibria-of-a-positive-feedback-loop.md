# Stability of the equilibria of a positive feedback loop

1. **Linear systems.** Let $K\subset\mathbb R^n$ be a [positivity cone](is-positivity-cone.md), let $A$ be a real $n\times n$ matrix whose eigenvalues all have negative real part and with $e^{tA}K\subseteq K$ for all $t\ge0$, let $b\in K$, and let $c\colon\mathbb R^n\to\mathbb R$ be a linear form with $c\ge0$ on $K$. Let $\kappa=-c\,A^{-1}b$, the constant output of $\dot x=Ax+bu$, $y=cx$ for the constant input $u=1$, and let $M=A+bc$ be the matrix of the closed loop $u=y$. Then $\kappa\ge0$, and

    - if $\kappa<1$, then all eigenvalues of $M$ have negative real part;
    - if $\kappa=1$, then $\det M=0$;
    - if $\kappa>1$, then $M$ has a positive eigenvalue with an eigenvector in $K$.

2. **The loop.** Let a [monotone](is-monotone.md) [system](iosystem.md) $\dot x=f(x,u)$, $y=h(x)$ with state space $X$ and input set $U$ have a [non-degenerate characteristic](is-nondegenerate-characteristic.md) $k_X$ on $U$, and let $k_Y=h\circ k_X$. Let $u_0=k_Y(u_0)$ be a fixed point which is an interior point of $U$ and for which $x_0=k_X(u_0)$ is an interior point of $X$. Then $k_Y$ is differentiable at $u_0$ and $k_Y'(u_0)\ge0$. The equilibrium $x_0$ of the closed loop $\dot x=f(x,h(x))$ is locally exponentially stable if $k_Y'(u_0)<1$. If $k_Y'(u_0)>1$, it is unstable, and the Jacobian of the closed loop at $x_0$ has a positive eigenvalue.

## Depends on

- [Is Positivity Cone](is-positivity-cone.md)
- [IOSystem](iosystem.md)
- [Is Monotone](is-monotone.md)
- [Is Nondegenerate Characteristic](is-nondegenerate-characteristic.md)

## Proof depends on

- [Eigenvalues of the positive feedback loop of a cone-preserving linear system](eigenvalues-of-a-cone-preserving-linear-feedback-loop.md), which is item 1
- [The spectral abscissa of a matrix whose exponentials preserve a cone is an eigenvalue](spectral-abscissa-of-a-cone-preserving-exponential.md), for the stability of the linearization at the equilibrium of the open loop
- [Multiplicative matrix determinant lemma for invertible matrices](../../../../../LinearAlgebra/determinants-and-matrix-identities/block-determinants-and-schur-complements/matrix-determinant-lemma/det-add-vec-mul-vec-of-is-unit-det.md)
- [Differentiability in the initial point](../../../../../Analysis/ordinary-differential-equations/dependence-on-initial-data/has-fderiv-at-solutions-initial.md)
- [Implicit function theorem](../../../../../Analysis/real-functions/multivariable-calculus/inverse-and-implicit-functions/implicit-function-theorem.md)
- [Lyapunov's indirect method with existence of solutions](../../../../../Analysis/ordinary-differential-equations/stability-and-bifurcation/lyapunov-s-indirect-method/exists-solution-and-decay-of-cont-diff-a.md)
- [Lyapunov's indirect method, instability](../../../../../Analysis/ordinary-differential-equations/stability-and-bifurcation/lyapunov-s-indirect-method/exists-unstable-of-has-fderiv-at.md)
- [Laplace transform of the matrix exponential and of the state of a linear system](../../../../../Analysis/control-theory/realization-theory/laplace-transform-of-the-state-of-a-linear-system.md), for $(z-A)^{-1}=\int_0^\infty e^{-zt}e^{tA}\,dt$

## Expansion

First compare the statement with the criterion in the paper of D. Angeli, J. E. Ferrell and E. D. Sontag, *Proc. Natl. Acad. Sci. USA* 101 (2004), 1822–1827, and find its place there. The first item, which reads the eigenvalues of $M$ off the transfer function $c(z-A)^{-1}b$, and the fact that the largest real part of the eigenvalues of a matrix with $e^{tA}K\subseteq K$ is itself an eigenvalue have pages of their own, listed first under Proof depends on.

## Related topics

- [Equilibria of the positive feedback loop](bij-on-fixed-points-equilibria.md): all equilibria of the closed loop come from fixed points of $k_Y$.
- [Generic convergence of the positive feedback loop](ae-tendsto-stable-equilibrium.md): almost all solutions of a strongly monotone closed loop converge to equilibria with $k_Y'(u_0)<1$.

## Sources

- D. Angeli and E. D. Sontag, *Multi-stability in monotone input/output systems*, *Systems & Control Letters* 51 (2004), 185–202, Theorem 3, for the stability of the equilibria in terms of the slope of the characteristic (not read; unverified). The form given here and its proof are derived here.
