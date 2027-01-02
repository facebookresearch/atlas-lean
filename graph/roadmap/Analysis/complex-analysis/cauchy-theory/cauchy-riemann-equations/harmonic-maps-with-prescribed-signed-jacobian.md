# Harmonic maps with prescribed signed Jacobian

Let $\Omega\subset\mathbb C$ be a nonempty connected open set. Seek all single-valued $C^2$ maps $f:\Omega\to\mathbb C$ with both real components harmonic and with given **signed** real Jacobian $J=\det Df$ at every point. Neither injectivity nor constant sign is assumed. Translations of the target do not change $J$. More generally, identify two maps when one is obtained from the other by a real affine target transformation of determinant **one**; the input coordinates are fixed.

If $J\equiv0$, the solutions are precisely constants and the maps $c+v u$ for constants $c,v\in\mathbb C$ and a single-valued real harmonic function $u$. Otherwise apply these three tests.

**Polarization.** Require $J$ real valued and real analytic. Polarize its germ at a point $z_0$: replace each $(z-z_0)^m\overline{(z-z_0)}^n$ in its convergent real analytic expansion by $(z-z_0)^m\overline{(w-z_0)}^n$. Require the resulting germ to have a single-valued continuation to all of $\Omega\times\Omega$, holomorphic in $(z,\bar w)$, with $K(z,z)=J(z)$ and $K(w,z)=\overline{K(z,w)}$. The diagonal specifies at most one such kernel.

**Inertia.** For every finite list in $\Omega$, the Hermitian matrix $[K(z_i,z_j)]$ must have at most one positive and at most one negative eigenvalue, counted with multiplicity. Let $r$ be the maximum rank of these matrices. For nonzero data passing this test, $r=1$ or $2$, and there are holomorphic functions $a,b$ on $\Omega$ with

$$K(z,w)=a(z)\overline{a(w)}-b(z)\overline{b(w)}.$$

Fix one such pair; at rank one, fix one in which $a$ or $b$ is identically zero (such a pair exists).

**Periods.** For every piecewise smooth closed curve $\gamma$ set $P_\gamma=\oint_\gamma a(z)dz$, $Q_\gamma=\oint_\gamma b(z)dz$. Require **one** unit complex number $\tau$ such that

$$\tau P_\gamma+\overline{Q_\gamma}=0\quad\text{for all }\gamma.$$

These conditions are necessary and sufficient. For every passing $\tau$ take a square root $\lambda$ on the unit circle and integrate the complex-valued one-form $\lambda a(z)dz+\overline{\lambda b(z)dz}$. Apply arbitrary real determinant-one affine maps to its primitive. This gives all solutions, without requiring the two holomorphic forms to have individual single-valued primitives.

At rank two there is exactly **one affine equivalence class per passing $\tau$**; the two square roots are redundant. When all periods vanish, the classes thus form the whole phase circle modulo the square-root sign. When some period is nonzero, there is at most one class, and exactly one if the period test passes. At rank one, both individual periods must vanish and, in the realizable case, there is a single affine class. These assertions concern the rank of the *polarized kernel*, not the pointwise rank of $Df$.

## Depends on

- [Holomorphic function](holomorphic-function.md): the functions $a,b$ and the kernel $K$, holomorphic in $z$ and in $\bar w$.
- [Is Harmonic On](../../../potential-theory/uniqueness-and-growth-of-harmonic-functions/amr22-problem3027/is-harmonic-on.md): the two real components of $f$ are harmonic.
- [Real-analytic functions on open subsets of $\mathbb{R}^n$](../../../potential-theory/regularity-of-harmonic-functions/real-analytic-function.md): the polarization test asks $J$ to be real analytic.
- [Sylvester's law of inertia](../../../../LinearAlgebra/bilinear-and-quadratic-forms/sylvester-s-law-of-inertia/sylvester-law-of-inertia.md): the inertia test counts positive and negative eigenvalues; its Hermitian analogue is meant.
- [Piecewise smooth path in the complex plane](../contour-integrals-and-antiderivatives/piecewise-smooth-plane-path.md): the closed curves $\gamma$ of the period test.
- [Complex integral along a piecewise smooth path](../contour-integrals-and-antiderivatives/integral-on-a-piecewise-smooth-plane-path.md): the periods $P_\gamma$ and $Q_\gamma$.

## Proof depends on

- [Continuous partial derivatives satisfying the Cauchy–Riemann equations give complex differentiability](cauchy-riemann-sufficient-condition.md): holomorphy of $f_z$ and $\overline{f_{\bar z}}$.
- [Analyticity of the complex gradient of a harmonic function](../../../potential-theory/harmonic-functions-in-the-plane/analyticity-of-the-complex-gradient.md): the coefficients $f_z$ and $\overline{f_{\bar z}}$ are holomorphic.
- [A function holomorphic on a closed disc is the sum of its Cauchy power series](../cauchy-integral-theorem-and-formula/differentiable-on-has-f-power-series-on-ball.md): local power series of $a$ and $b$.
- [A function with zero derivative on a region is constant](zero-derivative-on-region-is-constant.md): primitives on a connected domain differ by constants.
- [A primitive constructed from vanishing closed-path integrals](../contour-integrals-and-antiderivatives/primitive-from-vanishing-closed-path-integrals.md): a global primitive exists once all periods vanish.
- [Identity theorem for agreement on a sequence](../isolated-singularities-laurent-series-and-residues/local-normal-form-of-holomorphic-functions/identity-theorem-for-agreement-on-a-sequence.md): extends $b_f=\eta a_f$ from a disc to the whole domain when $J\equiv0$.

## Expansion

A good expansion links:

- Uniqueness of a function holomorphic in $(z,\bar w)$ on $\Omega\times\Omega$ from its values on the diagonal $w=z$.
- Factorization of a Hermitian kernel of finite rank: a nonzero Hermitian kernel whose matrices have at most one positive and one negative eigenvalue is $a(z)\overline{a(w)}-b(z)\overline{b(w)}$, unique up to $U(1,1)$.
- The matrices preserving $\operatorname{diag}(1,-1)$ with determinant one are $\begin{pmatrix}\alpha&\beta\\\bar\beta&\bar\alpha\end{pmatrix}$, $|\alpha|^2-|\beta|^2=1$, and they act as the real maps $v\mapsto\alpha v+\beta\bar v$ of determinant one.
- A page for the Jacobian determinant of a real $C^1$ map of the plane, with $\det Df=|f_z|^2-|f_{\bar z}|^2$.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=29), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §1.4.3, Example 1.4.7, (1.4.13)–(1.4.15), printed p. 19, for the Laplace and Cauchy–Riemann equations and the harmonicity of the two components of a holomorphic function.

The main result is derived here.
