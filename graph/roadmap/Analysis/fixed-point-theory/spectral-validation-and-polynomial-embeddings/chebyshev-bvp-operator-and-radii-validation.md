# Chebyshev zero-finding operator and radii-polynomial validation for boundary value problems

A boundary value problem for an analytic autonomous vector field on $[-1, 1]$, with affine boundary conditions, a prescribed endpoint value and auxiliary parameters that balance the count of equations, is equivalent to a zero-finding problem for a parameter vector and the Chebyshev coefficients of the solution, which the radii-polynomial criterion of the initial value case validates.

Let $n \ge 1$, let $\Psi : \mathbb{R}^n \to \mathbb{R}^n$ be real analytic, and keep the notation of [the initial value case](chebyshev-ivp-operator-and-radii-validation.md): Chebyshev polynomials $T_k$, componentwise vector inequalities, the weights $\omega^s_k$ ($\omega^s_0 = 1$, $\omega^s_k = |k|^s$ for $k \ne 0$), and Chebyshev coefficients $c_k = c_k(a)$ of $\Psi(u(t))$ for $u(t) = a_0 + 2 \sum_{k \ge 1} a_k T_k(t)$.

**1. Boundary value problem and integral form (Lessard–Reinhardt 2014, Section 1, Eqs. (10)–(11)).** Let $p \ge 1$. The data are, for each parameter $\theta \in \mathbb{R}^p$, an affine map $G_\theta : \mathbb{R}^{2n} \to \mathbb{R}^p$ and a point $p_1(\theta) \in \mathbb{R}^n$; either may be independent of $\theta$, and the parameter is introduced so that the number of equations matches the number of unknowns. The problem is to find $\theta \in \mathbb{R}^p$ and $u : [-1, 1] \to \mathbb{R}^n$ with

$$
u' = \Psi(u) \text{ on } [-1, 1], \qquad G_\theta(u(-1), u(1)) = 0, \qquad u(1) = p_1(\theta).
$$

Integrating the differential equation from $t$ to $1$, a pair $(\theta, u)$ solves this problem if and only if $F(\theta, u) = 0$, where

$$
F(\theta, u)(t) := \begin{pmatrix} G_\theta(u(-1), u(1)) \\ u(t) + \int_{t}^{1} \Psi(u(s)) \, ds - p_1(\theta) \end{pmatrix} \qquad (t \in [-1, 1]).
$$

**2. Coefficient space (same source, Eq. (13)).** Fix $s > 1$. The unknown is $x = (x_k)_{k \ge -1}$ with $x_{-1} = \theta \in \mathbb{R}^p$ and $x_k = a_k \in \mathbb{R}^n$ for $k \ge 0$, in the Banach space $X^s$ of such sequences with $\|x\|_s := \sup_{k \ge -1} \|x_k\|_\infty \, \omega^s_k < \infty$ (here $\omega^s_{-1} = 1$). The space $X^{s-1}$ is defined by the same formula with exponent $s - 1$.

**3. The BVP operator (same source, Eq. (12)).** Let $\eta(\theta, a) := G_\theta(u(-1), u(1)) \in \mathbb{R}^p$ be the boundary condition expressed through the coefficients, using $u(1) = a_0 + 2 \sum_{k \ge 1} a_k$ and $u(-1) = a_0 + 2 \sum_{k \ge 1} (-1)^k a_k$. The BVP operator $f(x) = (f_k(x))_{k \ge -1}$ is

$$
f_{-1}(x) := \eta(\theta, a), \qquad f_0(x) := a_0 + c_0 + \frac{c_1}{2} - 2 \sum_{j \ge 2} \frac{c_j}{j^2 - 1} - p_1(\theta), \qquad f_k(x) := 2k \, a_k + c_{k+1} - c_{k-1} \quad (k \ge 1).
$$

**4. Equivalence and regularity (same source, Lemma 2.1).** Let $x \in X^s$ and assume $\sup_{k \ge 0} \|c_k\|_\infty \, \omega^s_k < \infty$ (true for polynomial $\Psi$). Then $f(x) \in X^{s-1}$; a zero of $f$ in $X^s$ lies in $X^{s'}$ for every $s' > 1$; and $u = a_0 + 2 \sum_{k \ge 1} a_k T_k$ together with $\theta$ satisfies $F(\theta, u) = 0$ if and only if $f(x) = 0$.

**5. Validation (same source, Eqs. (15)–(23), Definition 2.1 and Theorem 2.1, case $k_0 = -1$).** Build the Galerkin projection on $\mathbb{R}^{p + nm}$, the invertible matrix $A_m$, the bijective linear operator $A : X^{s-1} \to X^s$ (equal to $A_m$ on the coordinates $x_{-1}, x_0, \dots, x_{m-1}$ and to $x_k \mapsto x_k / (2k)$ for $k \ge m$), the Newton-like operator $T(x) = x - A f(x)$ and the balls $B(r)$, $B_{\bar{x}}(r)$ in $X^s$ exactly as in the initial value case, now with indices starting at $k = -1$. Fix $r > 0$ and assume that on an open set $U \subseteq X^s$ containing $B_{\bar{x}}(r)$ every $x$ satisfies the hypothesis of item 4 and $f : U \to X^{s-1}$ is Fréchet differentiable. Let bounds $Y_k$, $Z_k(r)$ ($k \ge -1$, in $\mathbb{R}^p$ for $k = -1$ and in $\mathbb{R}^n$ for $k \ge 0$), an integer $M \ge m$ and a tail bound $\bar{Z}_M(r)$ satisfy the same inequalities, and define $p_{-1}(r) := Y_{-1} + Z_{-1}(r) - r \mathbf{1}_p$, $p_k(r)$ for $0 \le k \le M - 1$ and $p_M(r)$ by the same formulas. If every entry of every $p_k(r)$, $-1 \le k \le M$, is negative, then $T$ is a contraction of $B_{\bar{x}}(r)$ into itself and $f$ has exactly one zero $\tilde{x} = (\tilde{\theta}, \tilde{a})$ in $B_{\bar{x}}(r)$; by item 4 it gives a solution of the boundary value problem.

## Depends on

- [Chebyshev zero-finding operator and radii-polynomial validation for initial value problems](chebyshev-ivp-operator-and-radii-validation.md)

## Proof depends on

- [Banach's fixed-point theorem: existence](../banach-contraction-principle/fixed-point-is-fixed-pt.md)
- [Banach's fixed-point theorem: uniqueness](../banach-contraction-principle/fixed-point-unique.md)

## Remarks

The source's claims beyond the statement above. Lessard and Reinhardt apply the BVP operator to even homoclinic orbits of the Gray–Scott equation, imposing $u(1) = P(\theta)$ for a validated parameterization $P$ of the local stable manifold of the steady state, and verify 297 such orbits at the parameter values listed in their Theorem 3.2 (Section 3.2, Eqs. (33)–(37) and Theorem 3.2).

## Sources

- J.-P. Lessard and C. Reinhardt, *Rigorous numerics for nonlinear differential equations using Chebyshev series*, SIAM J. Numer. Anal. 52(1) (2014), 1–22, Section 1, Eqs. (10)–(13), Section 2, Lemma 2.1, Eqs. (15)–(23), Definition 2.1 and Theorem 2.1, and Section 3.2, Eqs. (33)–(37) and Theorem 3.2, [DOI:10.1137/13090883X](https://doi.org/10.1137/13090883X).
