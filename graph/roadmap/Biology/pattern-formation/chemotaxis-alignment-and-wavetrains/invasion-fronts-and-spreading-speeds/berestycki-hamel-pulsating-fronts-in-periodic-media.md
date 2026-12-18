# Berestycki-Hamel theorem on existence of pulsating traveling fronts in periodic excitable media

Reaction–diffusion–advection equations with periodic coefficients admit pulsating traveling fronts; for KPP nonlinearities they exist exactly for speeds above a minimal speed given by periodic principal eigenvalues.

Let $L_1, \dots, L_N > 0$ and let $A(x)$ (uniformly elliptic symmetric matrix field of class $C^{1,\alpha}$), $q(x)$ (vector field of class $C^{1,\alpha}$ with $\nabla\cdot q = 0$ and zero cell average) and $f(x, u)$ be $(L_1, \dots, L_N)$-periodic in $x$, with $f(x, 0) = f(x, 1) = 0$, $\partial_u f(x, 0) > 0$ and $0 < f(x, u) \le \partial_u f(x, 0)u$ for $0 < u < 1$ (KPP). Consider $u_t = \nabla\cdot(A\nabla u) + q\cdot\nabla u + f(x, u)$ in $\mathbb{R}^N$. For a unit vector $e$, a pulsating front of speed $c$ is a solution $u(t, x) = U(x\cdot e - ct, x)$ with $U(s, \cdot)$ periodic, $U(-\infty, \cdot) = 1$ and $U(+\infty, \cdot) = 0$ uniformly. For $\lambda \in \mathbb{R}$ let $k(\lambda)$ be the principal periodic eigenvalue of $\psi \mapsto e^{\lambda x\cdot e}\left( \nabla\cdot(A\nabla) + q\cdot\nabla + \partial_u f(x, 0) \right)\left( e^{-\lambda x\cdot e}\psi \right)$.

**Theorem (Berestycki–Hamel 2002).** Under the hypotheses above pulsating fronts in direction $e$ exist if and only if $c \ge c^*(e)$, where

$$
c^*(e) = \min_{\lambda > 0} \frac{k(\lambda)}{\lambda} > 0 .
$$

For combustion-type nonlinearities with an ignition temperature there is instead a unique speed. Fronts are increasing in time and their profiles are obtained as limits of problems in bounded cylinders.

## Depends on

None.

## Proof depends on

- [Krein–Rutman theorem for $C(K)$](../../../../Analysis/operator-theory/spectral-theory/krein-rutman.md)
- [Moser parabolic Harnack inequality](../../../../Analysis/partial-differential-equations/weak-solutions-of-parabolic-equations/parabolic-galerkin-regularity-and-semigroups/moser-parabolic-harnack-inequality.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Pulsating fronts and their reformulation on the periodicity cell
2. Construction in bounded domains and passage to the limit with Harnack estimates
3. Minimal speed characterization via periodic principal eigenvalues

## Sources

- [H. Berestycki and F. Hamel, *Front propagation in periodic excitable media*, Comm. Pure Appl. Math. 55 (2002), 949-1032](https://doi.org/10.1002/cpa.3022)
