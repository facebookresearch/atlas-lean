# Chebyshev zero-finding operator and radii-polynomial validation for initial value problems

The integral form of an initial value problem for an analytic autonomous vector field on $[-1, 1]$ is equivalent to a zero-finding problem for the Chebyshev coefficients of the solution, and the negativity of finitely many radii polynomials at one radius certifies a unique zero near a numerical approximation.

Let $n \ge 1$, let $\Psi : \mathbb{R}^n \to \mathbb{R}^n$ be real analytic, and let $p_0 \in \mathbb{R}^n$. The Chebyshev polynomials are $T_0(t) = 1$, $T_1(t) = t$, $T_{k+1}(t) = 2t T_k(t) - T_{k-1}(t)$, so $T_k(\cos \theta) = \cos(k\theta)$, $T_k(1) = 1$ and $T_k(-1) = (-1)^k$. On $\mathbb{R}^n$ use the maximum norm $\|\cdot\|_\infty$; inequalities between vectors are componentwise, and $|v|$ is the componentwise absolute value.

**1. Integral form (Lessard–Reinhardt 2014, Section 1, Eq. (7)).** A function $u : [-1, 1] \to \mathbb{R}^n$ solves $u' = \Psi(u)$ with $u(-1) = p_0$ if and only if $F(u) = 0$, where

$$
F(u)(t) := p_0 + \int_{-1}^{t} \Psi(u(s)) \, ds - u(t) \qquad (t \in [-1, 1]).
$$

**2. Coefficient space (same source, Eqs. (3), (4) and (13)).** Fix $s > 1$ and weights $\omega^s_0 := 1$, $\omega^s_k := |k|^s$ for $k \ne 0$. The space $X^s$ consists of sequences $x = (x_k)_{k \ge 0}$ with $x_k \in \mathbb{R}^n$ and $\|x\|_s := \sup_{k \ge 0} \|x_k\|_\infty \, \omega^s_k < \infty$. The same formula with any real exponent $\sigma$ in place of $s$ (weights $\omega^\sigma_0 = 1$, $\omega^\sigma_k = |k|^\sigma$) defines the Banach space $X^\sigma$; in particular $X^{s-1}$ is the space with $\sup_{k \ge 0} \|x_k\|_\infty \, \omega^{s-1}_k < \infty$.

**3. The IVP operator (same source, Eqs. (2), (8) and (9)).** For $x = (a_k)_{k \ge 0} \in X^s$ put $u(t) = a_0 + 2 \sum_{k \ge 1} a_k T_k(t)$ and let $c_k = c_k(a) \in \mathbb{R}^n$ be the Chebyshev coefficients of the composition, $\Psi(u(t)) = c_0 + 2 \sum_{k \ge 1} c_k T_k(t)$. When $\Psi$ is polynomial, each $c_k$ is a polynomial in the discrete convolutions $(a b)_k = \sum_{k_1 + k_2 = k,\ k_1, k_2 \in \mathbb{Z}} a_{|k_1|} b_{|k_2|}$ of the coefficient sequences. The IVP operator $f(x) = (f_k(x))_{k \ge 0}$ is

$$
f_0(x) := p_0 - a_0 + c_0 - \frac{c_1}{2} - 2 \sum_{j \ge 2} \frac{(-1)^j}{j^2 - 1} \, c_j, \qquad f_k(x) := 2k \, a_k + c_{k+1} - c_{k-1} \quad (k \ge 1).
$$

**4. Equivalence and regularity (same source, Lemma 2.1).** Let $x \in X^s$ and assume the composition coefficients satisfy $\|c\|_s := \sup_{k \ge 0} \|c_k\|_\infty \, \omega^s_k < \infty$; this holds for every polynomial $\Psi$. Then $f(x) \in X^{s-1}$. If $f(x) = 0$, then $x \in X^{s'}$ for every $s' > 1$, so the coefficients decay faster than any power of $k$. Finally, $u = a_0 + 2 \sum_{k \ge 1} a_k T_k$ satisfies $F(u) = 0$ if and only if $f(x) = 0$.

**5. Newton-like operator (same source, Eqs. (15)–(18)).** Fix $m > 1$, let $\Pi_m x := (x_k)_{k=0}^{m-1}$, and let $f^{(m)}(x_F) := \Pi_m f(x_F, 0, 0, \dots)$ be the Galerkin projection on $\mathbb{R}^{nm}$. Let $\bar{x} = (\bar{x}_F, 0, 0, \dots)$ with $f^{(m)}(\bar{x}_F) \approx 0$, and let $A_m$ be an invertible $nm \times nm$ matrix approximating $Df^{(m)}(\bar{x}_F)^{-1}$. Define the linear operator $A : X^{s-1} \to X^s$ by $(A x)_k := (A_m \Pi_m x)_k$ for $0 \le k \le m - 1$ and $(A x)_k := x_k / (2k)$ for $k \ge m$ (the source's Eq. (17), applied with exponent $s - 1$); it is bijective because $A_m$ is invertible. Set $T(x) := x - A f(x)$, and let $B(r) := \{ x \in X^s : \|x\|_s \le r \}$ and $B_{\bar{x}}(r) := \bar{x} + B(r)$.

**6. Radii polynomials and validation (same source, Eqs. (19)–(23), Definition 2.1 and Theorem 2.1).** Let $r > 0$, and assume that on an open set $U \subseteq X^s$ containing $B_{\bar{x}}(r)$ every $x$ satisfies the hypothesis of item 4 and $f : U \to X^{s-1}$ is Fréchet differentiable, so that $T : U \to X^s$ is Fréchet differentiable. Let $Y_k, Z_k(r) \in \mathbb{R}^n$ with nonnegative entries satisfy, for every $k \ge 0$,

$$
\big| [T(\bar{x}) - \bar{x}]_k \big| \le Y_k, \qquad \sup_{\xi_1, \xi_2 \in B(r)} \big| [DT(\bar{x} + \xi_1) \xi_2]_k \big| \le Z_k(r).
$$

Suppose there is an integer $M \ge m$ such that $Y_k = 0$ for all $k \ge M$, and a vector $\bar{Z}_M(r) \in \mathbb{R}^n$ with nonnegative entries such that $Z_k(r) \le \bar{Z}_M(r) / \omega^s_k$ for all $k \ge M$. With $\mathbf{1}_n = (1, \dots, 1) \in \mathbb{R}^n$, define the finite radii polynomials and the tail radii polynomial by

$$
p_k(r) := Y_k + Z_k(r) - \frac{r}{\omega^s_k} \mathbf{1}_n \quad (0 \le k \le M - 1), \qquad p_M(r) := \bar{Z}_M(r) - r \, \mathbf{1}_n .
$$

If every entry of $p_k(r)$ is negative for every $0 \le k \le M$, then $T$ maps $B_{\bar{x}}(r)$ into itself as a contraction, and $f$ has exactly one zero $\tilde{x} = (\tilde{a}_k)_{k \ge 0}$ in $B_{\bar{x}}(r)$. By item 4, $u(t) = \tilde{a}_0 + 2 \sum_{k \ge 1} \tilde{a}_k T_k(t)$ then solves $u' = \Psi(u)$ on $[-1, 1]$ with $u(-1) = p_0$.

## Depends on

- [Chebyshev coefficients](../../approximation-theory/chebyshev-series-and-interpolation/cheb-coeff.md)
- [Chebyshev series of Lipschitz functions](../../approximation-theory/chebyshev-series-and-interpolation/has-sum-cheb-coeff-of-lipschitz.md)

## Proof depends on

- [Banach's fixed-point theorem: existence](../banach-contraction-principle/fixed-point-is-fixed-pt.md)
- [Banach's fixed-point theorem: uniqueness](../banach-contraction-principle/fixed-point-unique.md)

## Sources

- J.-P. Lessard and C. Reinhardt, *Rigorous numerics for nonlinear differential equations using Chebyshev series*, SIAM J. Numer. Anal. 52(1) (2014), 1–22, Section 1, Theorem 1.1, Eqs. (2)–(4), (7)–(9) and (13), and Section 2, Lemma 2.1, Eqs. (15)–(23), Definition 2.1 and Theorem 2.1, [DOI:10.1137/13090883X](https://doi.org/10.1137/13090883X).
