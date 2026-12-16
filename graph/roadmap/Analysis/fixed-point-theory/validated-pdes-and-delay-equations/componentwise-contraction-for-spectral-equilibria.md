# Componentwise contraction criterion for equilibria of spectrally expanded PDEs

A map on a box of algebraically shrinking widths around a Galerkin approximation that satisfies one image inequality per mode and a uniform contraction bound has exactly one fixed point in the box; applied to a Newton-like map of the Fourier coefficient equations of a dissipative PDE, this gives exactly one equilibrium near the numerical one.

**Theorem (Day–Lessard–Mischaikow, Theorem 2.1).** Fix an integer $m \ge 1$ and reals $r > 0$, $A_s > 0$ and $s \ge 2$. For each integer $k \ge 0$ let

$$
\tilde w_k := [-r, r] \quad (0 \le k < m), \qquad \tilde w_k := \left[ -\frac{A_s}{k^s}, \frac{A_s}{k^s} \right] \quad (k \ge m),
$$

and write $|\tilde w_k| := \max\{|x| : x \in \tilde w_k\}$, so $|\tilde w_k| = r$ for $k < m$ and $|\tilde w_k| = A_s k^{-s}$ for $k \ge m$. Let $\mathcal X$ be the real Banach space of real sequences $u = (u_k)_{k \ge 0}$ with finite norm $\|u\|_W := \sup_{k \ge 0} |u_k| / |\tilde w_k|$, so that $W := \prod_{k \ge 0} \tilde w_k$ is its closed unit ball. Let $\bar u = (\bar u_0, \dots, \bar u_{m-1}, 0, 0, \dots) \in \mathcal X$ be a Galerkin center, vanishing for $k \ge m$, and let $T$ map $\bar u + W$ into the real sequences, with components $T_n$. Suppose that for every $n \ge 0$ there are real numbers $Y_n$ and $K_n$ such that

$$
|T_n(\bar u) - \bar u_n| \le Y_n, \qquad |T_n(x) - T_n(y)| \le K_n \, \|x - y\|_W \quad \text{for all } x, y \in \bar u + W,
$$

and that

$$
Y_n + K_n < |\tilde w_n| \quad \text{for every } n \ge 0, \qquad K := \sup_{n \ge 0} \frac{K_n}{|\tilde w_n|} < 1.
$$

Then $T$ maps $\bar u + W$ into itself and has exactly one fixed point in $\bar u + W$.

In the source, $T(u) = u - J f(u)$, where $J$ is an invertible linear operator (an approximate inverse of $Df(\bar u)$) and $f = (f_k)_{k \ge 0}$ is a coefficient vector field for the PDE $u_t = L(u, \nu) + \sum_{p=0}^{d} c_p(\nu) u^p$ (Eq. (1.2)). The source does not derive the form of $f$ for an arbitrary orthogonal eigenbasis: it assumes, as a simplifying hypothesis in Section 1, that expanding (1.2) in a basis chosen from the eigenfunctions of $L(\cdot, \nu)$, the domain and the boundary conditions gives the system

$$
f_k(u) = \mu_k u_k + \sum_{p=0}^{d} \sum_{n_0 + n_1 + \dots + n_p = k} (c_p)_{n_0} u_{n_1} \cdots u_{n_p} \qquad (k \ge 0)
$$

(Eq. (1.3)), with indices $n_i \in \mathbb Z$, the conventions $u_{-n} = u_n$ and $(c_p)_{-n} = (c_p)_n$, and $\mu_k$ the eigenvalues of $L(\cdot, \nu)$. Because $J$ is invertible, fixed points of $T$ are exactly the zeros of $f$, so under that assumption the theorem gives exactly one equilibrium of the expanded system in $\bar u + W$.

## Depends on

None.

## Proof depends on

- [Fixed points of maps contracting on a complete invariant set](../banach-contraction-principle/exists-fixed-point-in-complete-invariant-set.md)

## Remarks

The source's claims beyond the statement above. Section 3.2 (Definitions 3.1–3.3) builds finite radii polynomials $P_0(r), \dots, P_{m-1}(r)$ and tail radii polynomials $P_k(r)$, $k \ge m$, from the Galerkin data so that $P_k(r) < 0$ forces $Y_k + K_k < |\tilde w_k|$; Theorem 3.4 states that if $|\mu_k| \to \infty$ and some $r > 0$ makes every $P_k(r)$ negative, the expanded system has a unique equilibrium in $\bar u + W(r)$, and Procedure 3.5 reduces the check to finitely many inequalities. Theorem 5.3 applies this, with interval arithmetic, to the even $2\pi/L_0$-periodic Swift–Hohenberg equation $u_t = \nu u - (1 + \partial_x^2)^2 u - u^3$ at $L_0 = 0.65$ with $m = 27$, $s = 4$ and $A_s = 0.002$: each computed point of the continuation branch of Figure 5.3 is the center of a set $\bar u_F + \prod_{k=0}^{26} [-\bar r, \bar r] \times \prod_{k \ge 27} [-0.002 k^{-4}, 0.002 k^{-4}]$ containing a unique equilibrium. The analogue with exponentially weighted $\ell^1$ norms is the [radii polynomial fixed-point enclosure theorem](../radii-polynomial-and-pde-cap/radii-polynomial-fixed-point-enclosure-theorem.md).

## Sources

- S. Day, J.-P. Lessard, and K. Mischaikow, *Validated continuation for equilibria of PDEs*, SIAM J. Numer. Anal. 45(4) (2007), 1398–1424; locators as in the accepted manuscript read (received November 23, 2005, accepted January 16, 2007; [author copy](https://www.math.mcgill.ca/jplessard/papers/validated_continuation.pdf)): Sections 1–2, Eq. (1.2), Eqs. (1.3), (2.1)–(2.6) and Theorem 2.1; Section 3.2, Definitions 3.1–3.3, Theorem 3.4 and Procedure 3.5; Section 5.2, Eq. (5.3) and Theorem 5.3, [DOI:10.1137/050645968](https://doi.org/10.1137/050645968).
