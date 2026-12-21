# Pseudoexpectations and Sum-of-Squares / Lasserre duality

Over the Boolean hypercube, feasible moment vectors of the level-$t$ Lasserre SDP coincide with degree-$2(t+1)$ pseudoexpectation functionals, and strong conic duality equates optimizing a polynomial over the Lasserre relaxation with finding the sharpest degree-$2(t+1)$ Sum-of-Squares certificate.

Let $n \ge 1$, $t \ge 0$, and let $\mathcal{P} = \{ g_1(x) \ge 0, \dots, g_m(x) \ge 0 \}$ be affine linear constraints (or polynomials of degrees $d_\ell \le 2(t+1)$) on $\{0, 1\}^n$, reduced modulo the Boolean ideal $\langle x_i^2 - x_i \rangle$. Let $D = t + 1$ and let $\mathbb{R}[x]_{\le k}$ denote polynomials of total degree at most $k$ modulo $\langle x_i^2 - x_i \rangle$.

1. (**Pseudoexpectation equivalence**) A linear functional $\tilde{\mathbb{E}} : \mathbb{R}[x]_{\le 2D} \to \mathbb{R}$ is a **degree-$2D$ pseudoexpectation** satisfying $\mathcal{P}$ if $\tilde{\mathbb{E}}[1] = 1$, $\tilde{\mathbb{E}}[p^2] \ge 0$ for all $p \in \mathbb{R}[x]_{\le D}$, and $\tilde{\mathbb{E}}[g_\ell p^2] \ge 0$ for all $\ell = 1, \dots, m$ and $p \in \mathbb{R}[x]_{\le D - \lceil d_\ell / 2 \rceil}$ (for linear constraints $d_\ell = 1$, $D - 1 = t$). Setting $y_I = \tilde{\mathbb{E}}[\prod_{i \in I} x_i]$ defines a bijection between degree-$2(t+1)$ pseudoexpectations and feasible moment vectors of the level-$t$ Lasserre SDP.

2. (**Strong SoS–Lasserre duality**) For every objective polynomial $f \in \mathbb{R}[x]_{\le 2D}$, assuming the primal Lasserre relaxation is feasible (equivalently, by the dual Slater condition below, no degree-$2D$ SoS refutation of $-1$ exists),

$$
\inf_{\tilde{\mathbb{E}}} \tilde{\mathbb{E}}[f] = \sup \bigl\{ c_0 \in \mathbb{R} : f - c_0 \text{ admits a degree-}2D \text{ Sum-of-Squares derivation from } \mathcal{P} \text{ mod } \langle x_i^2 - x_i \rangle \bigr\}.
$$

## Proof idea

Evaluating $\tilde{\mathbb{E}}[p^2]$ on $p(x) = \sum_{|I| \le D} c_I \prod_{i \in I} x_i$ gives the quadratic form $c^\top M_D(y) c$, so $\tilde{\mathbb{E}}[p^2] \ge 0$ is identical to $M_D(y) \succeq 0$, and similarly $\tilde{\mathbb{E}}[g_\ell p^2] \ge 0$ is identical to $M_{D - \lceil d_\ell/2 \rceil}(g_\ell * y) \succeq 0$. For (2), over the Boolean ideal the $2 \times 2$ principal minors of $M_D(y) \succeq 0$ with $y_\emptyset = 1$ force $0 \le y_J \le y_I \le 1$ whenever $I \subseteq J$ (in particular the feasible moment set is compact and bounded); consequently the Sum-of-Squares dual contains a strictly positive-definite Gram matrix (Slater's condition holds on the dual SDP, since adding a large constant $C$ to $f - c_0$ makes its Gram representation strictly interior), yielding zero duality gap by strong conic duality.

## Depends on

- [Lasserre moment semidefinite relaxation hierarchy](lasserre-moment-sdp-hierarchy.md)
- [Sums-of-Squares proof system](../../../Logic/proof-theory/proof-complexity/algebraic-and-semialgebraic-proof-systems/sums-of-squares-proof-system.md)

## Proof depends on

- [Lasserre moment semidefinite relaxation hierarchy](lasserre-moment-sdp-hierarchy.md)
- [Sums-of-Squares proof system](../../../Logic/proof-theory/proof-complexity/algebraic-and-semialgebraic-proof-systems/sums-of-squares-proof-system.md)
- [Strong duality under Slater's condition](../../../Analysis/convex-analysis-and-variations/optimality-conditions-duality-and-subdifferentials/lagrange-duality/dual-value-eq-primal-value-of-slater.md)

## Sources

- J. B. Lasserre, "Global optimization with polynomials and the problem of moments", *SIAM Journal on Optimization* 11(3) (2001), 796–817, <https://doi.org/10.1137/S1052623400366802>
- B. Barak and D. Steurer, "Sum-of-squares proofs and the quest toward optimal algorithms", *Proceedings of the International Congress of Mathematicians (ICM 2014)*, Vol. IV, 509–533, §2, <https://www.mathunion.org/fileadmin/IMU/ICM2014/ICM2014_V4.pdf>
- M. Laurent, "Sums of squares, moment matrices and optimization over polynomials", in *Emerging Applications of Algebraic Geometry*, IMA Vol. Math. Appl. 149, Springer, 2009, 157–270, §6, <https://doi.org/10.1007/978-0-387-09686-5_7>
