# Even homoclinic orbits of the Gray–Scott equation

At thirty explicit parameter points on the line $\gamma = 0.15$, away from the curve where homoclinic orbits are known in closed form, the steady Gray–Scott system has an even orbit homoclinic to the equilibrium $(1, 0)$; the proof is computer-assisted.

**Theorem (van den Berg–Mireles James–Lessard–Mischaikow, Theorem 1.1 and Corollary 1.2).** Consider the steady Gray–Scott system for $(u_1, u_2) : \mathbb R \to \mathbb R^2$,

$$
u_1'' = u_1 u_2^2 - \lambda (1 - u_1), \qquad u_2'' = \frac{1}{\gamma} \bigl( u_2 - u_1 u_2^2 \bigr),
$$

with parameters $\lambda, \gamma > 0$, whose equilibrium $(u_1, u_2) = (1, 0)$ corresponds to the equilibrium $(1, 0, 0, 0)$ of the first-order system in $(u, u')$. Fix $\bar\gamma = 0.15$ and set

$$
\sigma_k := \frac{3k}{200} \quad (k = -8, \dots, -1), \qquad \sigma_k := \frac{3k}{100} \quad (k = 1, \dots, 22), \qquad \lambda_k := \frac{1 + \sigma_k}{\bar\gamma},
$$

with $L := 1.7$ for $k < 0$ and $L := 1.2$ for $k > 0$. Then for each of the thirty nonzero indices $k \in \{-8, \dots, -1\} \cup \{1, \dots, 22\}$:

1. **Projected problem (Theorem 1.1):** let $(\lambda, \gamma) = (\lambda_k, \bar\gamma)$ and let $g$ be the Gray–Scott vector field on $\mathbb R^4$ rescaled by $L$, with the stable eigenvalues $\lambda_1, \lambda_2$ of $Dg(1, 0, 0, 0)$ and the eigenvectors $\xi_1, \xi_2$ of length $1.2$ fixed in Section 5.3, and $\Lambda_s := \operatorname{diag}(\lambda_1, \lambda_2)$; let $P = (P^{(0)}, P^{(1)})$ be the analytic chart of the local stable manifold of $(1, 0, 0, 0)$ that solves the invariance equation $g(P(\theta)) = DP(\theta) \Lambda_s \theta$ (Eq. (58)) with $P(0) = (1, 0, 0, 0)$ and $DP(0) = (\xi_1, \xi_2)$, on the open domain $\|\theta\|_\infty < \nu = 1.5$. Then there is a set $B_k = (\hat\theta, \hat u_h) + B(r, \omega) \subset \mathbb R^2 \times C[0, 1]^2$, the finite-and-tail box of the [projected problem](projected-bvp-for-symmetric-connecting-orbits.md) translated to a numerical piecewise-linear approximation $(\hat\theta, \hat u_h)$, with tail weight $\omega = 0.01$ and radius $r \le 0.003$, that contains exactly one solution $(\tilde\theta, \tilde u_1, \tilde u_2)$ of the boundary value problem

$$
u_1'' = L^2 \bigl( u_1 u_2^2 - \lambda (1 - u_1) \bigr), \qquad u_2'' = \frac{L^2}{\gamma} \bigl( u_2 - u_1 u_2^2 \bigr) \quad \text{on } [0, 1], \qquad u'(0) = 0, \quad u(1) = P^{(0)}(\theta), \quad u'(1) = P^{(1)}(\theta).
$$

2. **Homoclinic orbit (Corollary 1.2):** at $(\lambda, \gamma) = (\lambda_k, \bar\gamma)$ the Gray–Scott system has a symmetric (even) orbit homoclinic to $(1, 0)$.

The verification in Section 5.3 uses $m = 1200$ mesh intervals and parameterization order $N = 15$ for $k < 0$, and $m = 350$ and $N = 13$ for $k > 0$.

## Depends on

- [Projected boundary value problem and radii polynomials for symmetric connecting orbits](projected-bvp-for-symmetric-connecting-orbits.md)

## Proof depends on

- [Projected boundary value problem and radii polynomials for symmetric connecting orbits](projected-bvp-for-symmetric-connecting-orbits.md)

## Remarks

The source's claims beyond the statement above. For $\lambda = 1/\gamma$ with $0 < \gamma < 2/9$ the system has the explicit even homoclinic orbit $u_1(x) = 1 - 3\gamma / (1 + \zeta \cosh(x / \sqrt\gamma))$, $u_2(x) = 3 / (1 + \zeta \cosh(x / \sqrt\gamma))$ with $\zeta = (1 - 9\gamma/2)^{1/2}$, and these orbits persist for nearby parameters on lines $\gamma = \bar\gamma$; the source credits both facts to earlier work (Section 1, Eq. (9)). The source's index set in Theorem 1.1 also contains $k = 0$, where $\sigma_0 = 0$ gives $\lambda = 1/\bar\gamma$, a point of that explicit curve where Eq. (9) gives the orbit in closed form; Figure 1 and the proof in Section 5.3 treat the thirty values $k \ne 0$.

## Expansion

A full expansion splits the proof (Section 5) into: (1) the Gray–Scott vector field as a first-order system on $\mathbb R^4$ with the hyperbolic equilibrium $(1, 0, 0, 0)$, its two stable eigenvalues and eigenvectors for each $L$, and the non-resonance condition of Remark 5.1; (2) a polynomial approximation $P_N$ of the stable-manifold parameterization of order $N = 15$ ($k < 0$) or $N = 13$ ($k > 0$) on a domain of radius $\nu = 1.5$, with a rigorous truncation bound $\delta$ from Theorem 4.2 once the validation values of Definition 4.1 are verified; (3) a numerical zero of the finite-dimensional projection (Definition 2.3) on a mesh with $m = 1200$ ($k < 0$) or $m = 350$ ($k > 0$) and an injective approximate inverse $A_m^\dagger$; (4) the bounds $Y$ and $Z$ of Section 5.2 and a radius $r \le r^\ast = 0.003$, with tail weight $\omega = 0.01$, making every radii polynomial negative, which by the projected-problem theorem gives the unique solution in $B_k$; and (5) the extension of that solution, by the stable-manifold condition at $t = 1$ and evenness at $t = 0$, to an orbit on $\mathbb R$ homoclinic to $(1, 0)$.

## Sources

- J. B. van den Berg, J. D. Mireles James, J.-P. Lessard, and K. Mischaikow, *Rigorous numerics for symmetric connecting orbits: even homoclinics of the Gray–Scott equation*, SIAM J. Math. Anal. 43(4) (2011), 1557–1594; locators as in the [author copy](https://www.math.mcgill.ca/jplessard/papers/gray_scott.pdf) dated October 14, 2010: Section 1, Eqs. (8)–(10), Theorem 1.1 and Corollary 1.2; Section 4, Definition 4.1 and Theorem 4.2; Section 5, Remarks 5.1–5.3 and the proof of Theorem 1.1 in Section 5.3, [DOI:10.1137/100812008](https://doi.org/10.1137/100812008).
