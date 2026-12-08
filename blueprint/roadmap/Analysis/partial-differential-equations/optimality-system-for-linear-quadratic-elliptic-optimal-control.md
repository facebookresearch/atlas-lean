# Optimality system for linear-quadratic elliptic optimal control

**Theorem.** Let $n\ge1$ and let $\Omega\subset\mathbb R^n$ be bounded and open. Fix $\beta\in L^\infty(\Omega)$, $y_\Omega,u_a,u_b\in L^2(\Omega)$ with $u_a\le u_b$ almost everywhere, and $\lambda>0$. For every $u\in L^2(\Omega)$, the state $Su$ and adjoint $Pu$ belong to $H^1_0(\Omega)$ and weakly solve $-\Delta(Su)=\beta u$ and $-\Delta(Pu)=y_\Omega-Su$, respectively.

Define $J(u)=\tfrac12\lVert Su-y_\Omega\rVert_{L^2}^2+\tfrac\lambda2\lVert u\rVert_{L^2}^2$ and $U_{\mathrm{ad}}=\{u\in L^2(\Omega):u_a\le u\le u_b\text{ almost everywhere}\}$. There is a unique minimizer of $J$ on $U_{\mathrm{ad}}$. For each $u\in U_{\mathrm{ad}}$, it is a minimizer if and only if $u=\min(u_b,\max(u_a,\beta Pu/\lambda))$ almost everywhere.

There is also a unique minimizer of $J$ on $L^2(\Omega)$. For any such minimizer $u$, one has $u=\beta Pu/\lambda$ almost everywhere, and $Su$ weakly solves $-\Delta(Su)=\beta^2 Pu/\lambda$.

## Expansion

Statement prerequisites:

- [Existence and uniqueness of weak solutions of the abstract Poisson problem](weak-solutions-of-elliptic-equations/exists-unique-weak-solution.md)

## Background

- [Existence and uniqueness of the Tikhonov minimizer](../convex-analysis-and-variations/tikhonov-regularization/exists-unique-tikhonov-minimizer.md)
- [Sufficiency of the KKT conditions for convex problems](../convex-analysis-and-variations/lagrange-duality/kkt-sufficient.md)

## Sources

- S. Volkwein, *Optimal Control of Elliptic Partial Differential Equations*, lecture notes, University of Konstanz, <https://www.math.uni-konstanz.de/numerik/personen/volkwein/teaching/Optimal-Control-EPDEs.pdf>:
    - Theorems 2.10, 2.12, 2.14 and 2.15: existence and uniqueness of the optimal control for $\lambda > 0$ and a nonempty closed convex admissible set;
    - Lemmas 3.13–3.14: the adjoint $S^*z = \beta p$; Definition 3.16: the adjoint state; Theorem 3.17: the variational inequality (3.10);
    - Theorems 3.19–3.20: the projection formula as a necessary and sufficient condition, with the unconstrained optimality system (3.18);
    - Theorem 3.21: the multiplier form.

Volkwein assumes Lipschitz boundary in Assumption 1. For the bounded-open-set formulation, see `MathlibExt.Analysis.PDE.EllipticOptimalControl.elliptic_optimality_system`.
