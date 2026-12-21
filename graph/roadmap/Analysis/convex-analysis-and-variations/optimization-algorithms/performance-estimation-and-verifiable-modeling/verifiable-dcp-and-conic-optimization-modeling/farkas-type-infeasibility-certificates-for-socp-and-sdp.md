# Conic Farkas-type infeasibility certificates for LP, SOCP, and SDP

A vector $y \in F$ with $\mathcal{A}^* y \in \mathcal{K}^*$ and $\langle b, y \rangle < 0$ (equivalently $-\mathcal{A}^* y \in \mathcal{K}^*$ and $\langle b, y \rangle > 0$) is a verifiable certificate of primal infeasibility of $\{\mathcal{A} x = b,\, x \in \mathcal{K}\}$, and such a certificate exists if and only if $b$ lies outside the closure $\overline{\mathcal{A}(\mathcal{K})}$.

Let $E, F$ be finite-dimensional real inner-product spaces, let $\mathcal{K} \subseteq E$ be a closed convex cone with dual cone $\mathcal{K}^*$, let $\mathcal{A} \colon E \to F$ be linear, and let $b \in F$, $c \in E$.

**Soundness of strong primal infeasibility certificates:** If there exists $y \in F$ such that

$$
-\mathcal{A}^* y \in \mathcal{K}^* \qquad \text{and} \qquad \langle b, y \rangle > 0,
$$

then the primal feasible set $\{x \in \mathcal{K} : \mathcal{A} x = b\}$ is empty. Proof: if $x \in \mathcal{K}$ satisfied $\mathcal{A} x = b$, then $0 < \langle b, y \rangle = \langle \mathcal{A} x, y \rangle = -\langle x, -\mathcal{A}^* y \rangle \le 0$, a contradiction.

**Soundness of strong dual infeasibility certificates:** Symmetrically, if there exists $x \in \mathcal{K}$ with $\mathcal{A} x = 0$ and $\langle c, x \rangle < 0$, then the dual feasible set $\{(y, s) : \mathcal{A}^* y + s = c,\, s \in \mathcal{K}^*\}$ is empty (and whenever primal feasible, the primal is unbounded below).

**Conic Farkas characterization (closure condition):** A strong primal infeasibility certificate $y$ exists if and only if $b \notin \overline{\mathcal{A}(\mathcal{K})}$ (called **strong infeasibility**). Proof applies the strict hyperplane separation theorem to the point $b$ and the closed convex cone $\overline{\mathcal{A}(\mathcal{K})}$. When $\mathcal{A}(\mathcal{K})$ is closed (which holds automatically for polyhedral LP by Farkas' lemma, or when $\ker \mathcal{A} \cap \mathcal{K} = \{0\}$ for pointed $\mathcal{K}$), every infeasible instance admits a strong Farkas certificate.

## Depends on

- [Weak duality and strong duality for conic programs](../../../optimality-conditions-duality-and-subdifferentials/lagrange-duality/conic-duality.md)
- [Verifiable primal-dual optimality certificates for LP, SOCP, and SDP](conic-primal-dual-optimality-certificates.md)
- [Strong linear programming duality](../../../../../Geometry/convex-geometry/linear-and-integer-optimization/linear-programming/duality-and-certificates/strong-linear-programming-duality.md)

## Proof depends on

- [Weak duality and strong duality for conic programs](../../../optimality-conditions-duality-and-subdifferentials/lagrange-duality/conic-duality.md)
- [Strong linear programming duality](../../../../../Geometry/convex-geometry/linear-and-integer-optimization/linear-programming/duality-and-certificates/strong-linear-programming-duality.md)

## Sources

- A. Ben-Tal and A. Nemirovski, *Lectures on Modern Convex Optimization*, SIAM, 2001, Section 2.4, [doi:10.1137/1.9780898718829](https://doi.org/10.1137/1.9780898718829).
- M. Liu and G. Pataki, "Exact duals and short certificates of infeasibility and weak infeasibility in conic linear programming," *Mathematical Programming* 167(2):435–480, 2018, Section 1–2, [doi:10.1007/s10107-017-1136-5](https://doi.org/10.1007/s10107-017-1136-5).
