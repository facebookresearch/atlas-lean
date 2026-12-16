# Validated eigenpairs from a bordered system

Appending a normalization $\hat{v}^{\mathsf{T}} v = 1$ to the eigenvalue equation $Bv = \eta v$ makes a simple eigenpair an isolated zero of a square system; a residual bound and a bound on the inverse of the bordered Jacobian at an approximate eigenpair then certify a unique normalized eigenpair in an explicit ball.

**Setting.** Let $n \ge 1$ and $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$. Equip $\mathbb{K}^n \times \mathbb{K}$ with the maximum norm $\|(v, \eta)\| = \max(\|v\|_\infty, |\eta|)$, where $\|v\|_\infty = \max_i |v_i|$, and $(n+1) \times (n+1)$ matrices with the induced operator norm. Let $B \in \mathbb{K}^{n \times n}$, let $\hat{v} \in \mathbb{K}^n$ be a fixed normalization vector, and consider the bordered eigenvalue system

$$
G(v, \eta) := \bigl(Bv - \eta v,\ \hat{v}^{\mathsf{T}} v - 1\bigr) = (0, 0), \qquad (v, \eta) \in \mathbb{K}^n \times \mathbb{K},
$$

where $\hat{v}^{\mathsf{T}} v = \sum_i \hat{v}_i v_i$ (no complex conjugation). Its Jacobian at $(v, \eta)$ is the bordered matrix

$$
DG(v, \eta) = \begin{pmatrix} B - \eta I & -v \\ \hat{v}^{\mathsf{T}} & 0 \end{pmatrix}.
$$

**Theorem (Sander–Wanner, Proposition 16).** Let $(v^*, \eta^*) \in \mathbb{K}^n \times \mathbb{K}$, $\rho > 0$ and $K > 0$ satisfy

$$
\|Bv^* - \eta^* v^*\|_\infty \le \rho, \qquad |\hat{v}^{\mathsf{T}} v^* - 1| \le \rho, \qquad DG(v^*, \eta^*) \text{ is invertible with } \bigl\|DG(v^*, \eta^*)^{-1}\bigr\| \le K,
$$

and suppose $8K^2 \rho < 1$. Then for every $\delta$ with $2K\rho \le \delta \le 1/(4K)$ there is exactly one pair $(v, \eta) \in \mathbb{K}^n \times \mathbb{K}$ with $G(v, \eta) = (0, 0)$, $\|v - v^*\|_\infty \le \delta$ and $|\eta - \eta^*| \le \delta$. In particular the ball of radius $2K\rho$ about $(v^*, \eta^*)$ contains a normalized eigenpair of $B$, and no other normalized eigenpair lies within distance $1/(4K)$ of $(v^*, \eta^*)$.

The proof checks the hypotheses of the parameter-free case of the [constructive implicit function theorem](constructive-implicit-function-theorem.md) for $G$, whose Jacobian is Lipschitz with constant $2$ in this norm. At a normalized eigenpair $(v, \eta)$ whose eigenvalue $\eta$ has algebraic multiplicity at least two, the bordered Jacobian $DG(v, \eta)$ is singular, so the theorem cannot be applied with an approximation of such a pair. If moreover the eigenspace of $\eta$ has dimension at least two, the normalized eigenvectors of $\eta$ form a continuum and the eigenpair is not an isolated zero of $G$; a defective eigenvalue with a one-dimensional eigenspace can still give an isolated zero, at which the Jacobian is nevertheless singular.

## Depends on

None.

## Proof depends on

- [Constructive implicit function theorem](constructive-implicit-function-theorem.md)

## Sources

- E. Sander and T. Wanner, *Validated saddle-node bifurcations and applications to lattice dynamical systems*, SIAM J. Appl. Dyn. Syst. 15(3) (2016), 1690–1733, Section 3.6, (46) and Proposition 16 with its proof, and Section 2.1, Remark 3, [DOI:10.1137/16M1061011](https://doi.org/10.1137/16M1061011).
- J.-P. Lessard, *Rigorous verification of saddle-node bifurcations in ODEs*, Indag. Math. (N.S.) 27(4) (2016), 1013–1026, Section 3.1, (3.4)–(3.11), for the variant in which the phase condition fixes the largest component of the approximate eigenvector and the eigenpair is enclosed with the radii polynomials of Corollary 3, [DOI:10.1016/j.indag.2016.06.012](https://doi.org/10.1016/j.indag.2016.06.012). Numbering follows the author's version of the article.
