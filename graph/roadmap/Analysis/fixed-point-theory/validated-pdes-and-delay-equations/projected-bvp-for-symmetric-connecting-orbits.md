# Projected boundary value problem and radii polynomials for symmetric connecting orbits

An even orbit of $u'' = \Psi(u)$ homoclinic to a hyperbolic equilibrium is sought as a solution on $[0, 1]$ that starts with zero velocity and ends on a parameterized local stable manifold; this boundary value problem is an integral equation $F(\theta, u) = 0$ on $\mathbb R^n \times C[0, 1]^n$, and negativity of finitely many radii polynomials at one radius proves a unique zero near a piecewise linear approximation.

**Setting (van den Berg–Mireles James–Lessard–Mischaikow, Sections 1–2).** Let $n \ge 1$, let $\Psi : \mathbb R^n \to \mathbb R^n$ be continuously differentiable, let $L > 0$, and let $y = (u_+, 0) \in \mathbb R^{2n}$ be a hyperbolic equilibrium of the first-order system $u' = \tilde u$, $\tilde u' = L^2 \Psi(u)$ whose stable set $W^s(y)$, the set of initial points whose solution exists for all $t \ge 0$ and tends to $y$ as $t \to \infty$, is a manifold of dimension $n$. Let $P = (P^{(0)}, P^{(1)}) : D \to \mathbb R^n \times \mathbb R^n$ be a continuously differentiable map on an open neighborhood $D \subseteq \mathbb R^n$ of $0$ with $P(D) \subseteq W^s(y)$ (in the source, a parameterization of the local stable manifold given by a convergent power series, Eq. (6)). Define $F : D \times C[0, 1]^n \to \mathbb R^n \times C[0, 1]^n$ by

$$
F(\theta, u) := \left( P^{(1)}(\theta) - L^2 \int_0^1 \Psi(u(s)) \, ds, \; f(\theta, u) - u \right),
$$

$$
f(\theta, u)(t) := P^{(0)}(\theta) + (t - 1) L^2 \int_0^t \Psi(u(s)) \, ds + L^2 \int_t^1 (s - 1) \Psi(u(s)) \, ds .
$$

Fix a mesh $0 = t_0 < t_1 < \dots < t_m = 1$, let $\Pi_h$ send $v \in C[0, 1]$ to the piecewise linear interpolant of its values $v(t_0), \dots, v(t_m)$, and split $X := \mathbb R^n \times C[0, 1]^n = X_m \oplus X_\infty$ by $\Pi_m(\theta, u) := (\theta, \Pi_h u) \in X_m \cong \mathbb R^{n(m+2)}$ and $\Pi_\infty(\theta, u) := (0, (I - \Pi_h) u)$, with the max norm on $X_m$ and $\|\Pi_\infty(\theta, u)\|_{X_\infty} := \max_i \sup_{t \in [0, 1]} |((I - \Pi_h) u_i)(t)|$. When $P$ is given by a convergent power series, as in the source, fix a parameterization order $N$, let $P_N$ be its truncation to degree at most $N$, let $F_N$ be $F$ with $P$ replaced by $P_N$, and let $F^{(m,N)} := \Pi_m F_N |_{X_m}$ be the finite-dimensional projection of Definition 2.3; it is used only to compute the approximation and the matrix below, while the fixed-point map uses the exact $F$. For $\omega > 0$ and $r > 0$ let $B(r, \omega) := \{(\theta, u) : \|\Pi_m(\theta, u)\|_{X_m} \le r, \ \|\Pi_\infty(\theta, u)\|_{X_\infty} \le \omega r\}$.

**Theorem (van den Berg–Mireles James–Lessard–Mischaikow, Remark 2.1, Lemma 2.4 and Theorem 2.6).**

1. **Boundary value problem:** $(\theta, u)$ is a zero of $F$ if and only if $u \in C^2[0, 1]^n$ solves $u'' = L^2 \Psi(u)$ on $[0, 1]$ with $u'(0) = 0$, $u(1) = P^{(0)}(\theta)$ and $u'(1) = P^{(1)}(\theta)$.
2. **Newton-like operator:** Let $\hat w = (\hat \theta, \hat u_h) \in X_m$ with $\hat\theta \in D$, and let $A_m^\dagger$ be an injective linear map of $X_m$ (in the source, an approximate zero $\hat w$ of $F^{(m,N)}$ and an approximate inverse $A_m^\dagger$ of $DF^{(m,N)}(\hat w)$, assumptions A.1–A.4). Then $T := \Pi_m - A_m^\dagger \Pi_m F + \Pi_\infty (F + I)$ satisfies $T(\theta, u) = (\theta, u)$ if and only if $F(\theta, u) = 0$.
3. **Radii polynomials:** Fix $\omega > 0$. Let $Y_1, \dots, Y_{n(m+2)}, Y_\infty \ge 0$ bound the defect $T(\hat w) - \hat w$ componentwise on $X_m$ and in norm on $X_\infty$, and let $Z_1(r), \dots, Z_{n(m+2)}(r), Z_\infty(r)$ be polynomials with nonnegative coefficients such that, with $z := DT(\hat w + w_1) w_2$,

$$
\sup_{w_1, w_2 \in B(r, \omega)} |(\Pi_m z)_k| \le Z_k(r) \quad (1 \le k \le n(m+2)), \qquad \sup_{w_1, w_2 \in B(r, \omega)} \|\Pi_\infty z\|_{X_\infty} \le Z_\infty(r) .
$$

With the radii polynomials $p_k(r) := Y_k + Z_k(r) - r$ for $1 \le k \le n(m+2)$ and $p_{n(m+2)+1}(r) := Y_\infty + Z_\infty(r) - \omega r$, if some $r > 0$ with $\hat\theta + [-r, r]^n \subseteq D$ makes every $p_k(r)$ negative, then $T$ has exactly one fixed point, and $F$ exactly one zero, in $\hat w + B(r, \omega)$.

## Depends on

None.

## Proof depends on

- [Fixed points of maps contracting on a complete invariant set](../banach-contraction-principle/exists-fixed-point-in-complete-invariant-set.md)

## Remarks

The source's claims beyond the statement above. Rescaling time by $L$ turns $d^2 u / d\tau^2 = \Psi(u)$ into $u'' = L^2 \Psi(u)$, and the source uses a solution of part 1, whose endpoint lies on $W^s(y)$ and whose velocity vanishes at $t = 0$, to obtain an even orbit homoclinic to $u_+$. Section 3.2 obtains $P$ by the parameterization method, as a solution of the invariance equation $g(P(\theta)) = DP(\theta) \Lambda_s \theta$ with $P(0) = y$ and $DP(0)$ the matrix of stable eigenvectors; Theorem 4.2 bounds the truncation error of a polynomial approximation $P_N$, and Section 2.4 turns these bounds and spline interpolation estimates into explicit $Y$ and $Z$. Theorem 2.6 is described as a minor modification of earlier radii-polynomial theorems, including Theorem 3.4 of Day–Lessard–Mischaikow ([componentwise contraction criterion](componentwise-contraction-for-spectral-equilibria.md)).

## Sources

- J. B. van den Berg, J. D. Mireles James, J.-P. Lessard, and K. Mischaikow, *Rigorous numerics for symmetric connecting orbits: even homoclinics of the Gray–Scott equation*, SIAM J. Math. Anal. 43(4) (2011), 1557–1594; locators as in the [author copy](https://www.math.mcgill.ca/jplessard/papers/gray_scott.pdf) dated October 14, 2010: Section 1, Eqs. (1)–(7); Section 2.1, Eqs. (11)–(14) and Remark 2.1; Section 2.2, Definition 2.3; Section 2.3, assumptions A.1–A.4, Eqs. (20)–(28), Lemma 2.4, Definition 2.5 and Theorem 2.6; Section 3.2, Eqs. (57)–(58); Section 4, Theorem 4.2, [DOI:10.1137/100812008](https://doi.org/10.1137/100812008).
