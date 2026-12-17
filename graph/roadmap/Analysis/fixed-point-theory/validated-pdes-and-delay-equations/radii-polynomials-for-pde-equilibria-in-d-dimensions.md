# Radii polynomials for equilibria of polynomial PDEs on d-dimensional domains

For a polynomial PDE expanded in an eigenbasis indexed by $\mathbb Z^d$, a Newton-like map on a ball of an algebraically weighted sup-norm space is a contraction as soon as finitely many radii polynomials are negative at one radius, which proves a unique zero of the coefficient equations, and under the source's regularity hypotheses a unique equilibrium, near a Galerkin approximation.

**Setting (Gameiro–Lessard, Sections 1 and 3).** Consider $u_t = L(u, \lambda) + \sum_{n=2}^{p} q_n u^n$ on a domain $\Omega \subset \mathbb R^d$, where the Hilbert space $H$ of states has an orthogonal basis $\{\psi_{\mathbf k}\}_{\mathbf k \in \mathbb Z^d}$ of eigenfunctions of $L(\cdot, \lambda)$, independent of $\lambda$, with eigenvalues $\mu_{\mathbf k} = \mu_{\mathbf k}(\lambda)$, and $L$ has domain $D(L) = \{\sum_{\mathbf k} c_{\mathbf k} \psi_{\mathbf k} \in H : \sum_{\mathbf k} \mu_{\mathbf k} c_{\mathbf k} \psi_{\mathbf k} \text{ converges}\}$. Orthogonality and diagonalization alone do not fix the coefficients of products, so, as the source does (Eqs. (3)–(4)), assume the basis is normalized so that products of expansions obey the convolution law: the coefficients of $u^n$ for $u = \sum_{\mathbf k} c_{\mathbf k} \psi_{\mathbf k}$ are $\sum_{\mathbf k_1 + \dots + \mathbf k_n = \mathbf k} c_{\mathbf k_1} \cdots c_{\mathbf k_n}$, as for the exponentials $\psi_{\mathbf k}(x) = e^{i \mathbf k \cdot x}$ with $\psi_{\mathbf k} \psi_{\mathbf l} = \psi_{\mathbf k + \mathbf l}$. Then the equilibria with coefficients $c$ solve

$$
f_{\mathbf k}(c, \lambda) := \mu_{\mathbf k} c_{\mathbf k} + \sum_{n=2}^{p} q_n \sum_{\mathbf k_1 + \dots + \mathbf k_n = \mathbf k} c_{\mathbf k_1} \cdots c_{\mathbf k_n} = 0 \qquad (\mathbf k \in \mathbb Z^d),
$$

with the inner sum over $\mathbf k_1, \dots, \mathbf k_n \in \mathbb Z^d$. Fix decay rates $s = (s_1, \dots, s_d)$ with every $s_j \ge 2$, and set $\omega^{s_j}_{k} := 1$ if $k = 0$ and $\omega^{s_j}_{k} := |k|^{s_j}$ if $k \in \mathbb Z \setminus \{0\}$, and $\omega^s_{\mathbf k} := \prod_{j=1}^{d} \omega^{s_j}_{k_j}$. Let $X^s$ be the Banach space of sequences $x = (x_{\mathbf k})_{\mathbf k \in \mathbb Z^d}$ with $\|x\|_s := \sup_{\mathbf k} \omega^s_{\mathbf k} |x_{\mathbf k}| < \infty$, and $B(r) := \{x \in X^s : \|x\|_s \le r\}$. For $m = (m_1, \dots, m_d)$ let $F_m := \{\mathbf k \in \mathbb Z^d : |k_j| < m_j \text{ for all } j\}$. Fix $\lambda_0$, an approximate zero $\bar x \in X^s$ supported in $F_m$, a nonsingular matrix $J_m^{-1}$ on $\mathbb R^{F_m}$ (an approximate inverse of the Jacobian of the Galerkin projection of $f(\cdot, \lambda_0)$ to $F_m$), and assume $\mu_{\mathbf k}(\lambda_0) \ne 0$ for $\mathbf k \notin F_m$. Define $J^{-1}$ by $(J^{-1} x)_{F_m} := J_m^{-1} x_{F_m}$ and $(J^{-1} x)_{\mathbf k} := \mu_{\mathbf k}^{-1} x_{\mathbf k}$ for $\mathbf k \notin F_m$, and $T(x) := x - J^{-1} f(x, \lambda_0)$.

**Theorem (Gameiro–Lessard, Lemma 3.3 and Corollary 3.6).** Let $r > 0$, assume every component $T_{\mathbf k}$ is continuously differentiable on $\bar x + B(r)$, and let $Y_{\mathbf k}, Z_{\mathbf k} \ge 0$ satisfy

$$
\bigl| (T(\bar x) - \bar x)_{\mathbf k} \bigr| \le Y_{\mathbf k}, \qquad \sup_{b, c \in B(r)} \bigl| (DT(\bar x + b) c)_{\mathbf k} \bigr| \le Z_{\mathbf k} \qquad (\mathbf k \in \mathbb Z^d).
$$

1. **Contraction criterion (Lemma 3.3):** If $\sup_{\mathbf k} \omega^s_{\mathbf k} (Y_{\mathbf k} + Z_{\mathbf k}) < r$, there is exactly one $\tilde x \in \bar x + B(r)$ with $f(\tilde x, \lambda_0) = 0$, and moreover $\|\tilde x - \bar x\|_s < r$.
2. **Finitely many radii polynomials (Corollary 3.6):** Let $M = (M_1, \dots, M_d)$ with $M_j \ge m_j$, and suppose that for $\mathbf k \notin F_M$ the bounds have the form $Y_{\mathbf k} = 0$ and $Z_{\mathbf k} = r \tilde Z_M / \omega^s_{\mathbf k}$ with a number $\tilde Z_M \ge 0$ independent of $\mathbf k$. With the finite radii polynomials and the tail radii polynomial

$$
p_{\mathbf k}(r) := Y_{\mathbf k} + Z_{\mathbf k} - \frac{r}{\omega^s_{\mathbf k}} \quad (\mathbf k \in F_M), \qquad \tilde p_M(r) := \tilde Z_M - 1,
$$

if $p_{\mathbf k}(r) < 0$ for every $\mathbf k \in F_M$ and $\tilde p_M(r) < 0$, then the conclusion of part 1 holds.

The conclusion concerns zeros of the coefficient map $f(\cdot, \lambda_0)$ in $X^s$; reading such a zero as an equilibrium of the PDE uses the reconstruction hypotheses of Lemma 3.2, recalled below.

## Depends on

None.

## Proof depends on

- [Fixed points of maps contracting on a complete invariant set](../banach-contraction-principle/exists-fixed-point-in-complete-invariant-set.md)

## Remarks

The source's claims beyond the statement above. Lemma 2.1 bounds $d$-dimensional convolutions of sequences with $|c^{(j)}_{\mathbf k}| \le A_j / \omega^s_{\mathbf k}$ by constants times $1/\omega^s_{\mathbf k}$, and Lemmas 2.2 and 2.4 and Corollary 2.3 sharpen this inside and outside $F_M$. Lemma 3.2 shows that, if every equilibrium $u = \sum_{\mathbf k} c_{\mathbf k} \psi_{\mathbf k}$ of the PDE in $H$ has $c \in X^s$ and $\{\|\psi_{\mathbf k}\|\}$ is bounded, then equilibria of the PDE in $H$ correspond to zeros of $f$ in $X^s$; Remark 1.1 extends everything to complex coefficients. When $M_j \ge p(m_j - 1) + 1$ for all $j$, the choice $Y_{\mathbf k} = 0$ off $F_M$ is valid, and Lemma 3.4 constructs $\tilde Z_M$, a polynomial in $r$, from a lower bound $\tilde\mu_M \le |\mu_{\mathbf k}|$ for $\mathbf k \notin F_M$ (Eq. (24)). Section 5 uses this with interval arithmetic to prove equilibria of the Cahn–Hilliard and Swift–Hohenberg equations on two- and three-dimensional rectangles. The one-dimensional precursor is the [componentwise contraction criterion](componentwise-contraction-for-spectral-equilibria.md).

## Sources

- M. Gameiro and J.-P. Lessard, *Analytic estimates and rigorous continuation for equilibria of higher-dimensional PDEs*, J. Differential Equations 249(9) (2010), 2237–2268; locators as in the [author copy](https://www.math.mcgill.ca/jplessard/papers/DdimDomains.pdf) dated May 14, 2010: Section 1, Eqs. (2)–(6) and Remark 1.1; Section 2, Lemmas 2.1, 2.2, 2.4 and Corollary 2.3; Section 3, Lemmas 3.1–3.4, Definition 3.5, Eqs. (16)–(27) and Corollary 3.6; Section 5; Appendix A, Eq. (41).
