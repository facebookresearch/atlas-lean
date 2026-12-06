# De Giorgi–Nash theorem

Let $\Omega \subseteq \mathbb{R}^n$ be open and let $A(x) = (a^{ij}(x))$ be a symmetric $n \times n$ matrix whose entries are measurable functions on $\Omega$, with constants $0 < \lambda \le \Lambda$ such that

$$\lambda\, |\xi|^2 \le \xi \cdot A(x)\, \xi \le \Lambda\, |\xi|^2 \qquad \text{for all } x \in \Omega \text{ and } \xi \in \mathbb{R}^n .$$

Let $v \in H^1(\Omega)$ be a weak solution of

$$\operatorname{div}\bigl(A(x) \nabla v\bigr) = 0 \quad \text{in } \Omega,$$

that is, $\int_\Omega A \nabla v \cdot \nabla \varphi \, dx = 0$ for all $\varphi \in C^\infty_c(\Omega)$. Then there is $\alpha > 0$, depending only on $n$, $\lambda$ and $\Lambda$, such that $v$ is Hölder continuous with exponent $\alpha$ on every open set $\widetilde{\Omega}$ whose closure is a compact subset of $\Omega$, after a change on a set of measure zero, and

$$\|v\|_{C^{0,\alpha}(\widetilde{\Omega})} \le C\, \|v\|_{L^2(\Omega)}$$

with a constant $C$ that depends only on $n$, $\lambda$, $\Lambda$, $\Omega$ and $\widetilde{\Omega}$. For $\Omega = B_1$ and $\widetilde{\Omega} = B_{1/2}$, balls with the same centre, $C$ depends only on $n$, $\lambda$ and $\Lambda$.

Here $\|v\|_{C^{0,\alpha}(\widetilde{\Omega})} = \sup_{\widetilde{\Omega}} |v| + \sup_{x \ne y \in \widetilde{\Omega}} |v(x) - v(y)| / |x - y|^\alpha$.

No continuity of the coefficients is assumed. The estimate is invariant under the rescalings $v(x) \mapsto v(x_0 + r x)$, which keep the constants $\lambda$ and $\Lambda$ and do not bring the equation closer to the Laplace equation; this is what separates the theorem from the perturbative estimates of Schauder type.

## Depends on

- [Sobolev space $H^1(U)$](../mem-h1-on.md)
- [Weak solution of a divergence-form elliptic equation](../is-weak-solution-on.md)

## Expansion

This page is still to be broken down. A good expansion follows De Giorgi's proof in two steps, each on a page of its own: the bound of the supremum of a weak subsolution by its $L^2$ norm, and the decay of the oscillation, which gives the Hölder estimate from the bound of the supremum; with a page for the energy inequality of Caccioppoli type that both steps use.

## Sources

- X. Fernández-Real and X. Ros-Oton, *Regularity Theory for Elliptic PDE*, Zurich Lectures in Advanced Mathematics 28, EMS Press, 2022: Theorem 3.7 for the statement on a general domain, Theorem 3.17 for the unit ball, and Section 3.3 for the outline of De Giorgi's proof and the remark on scaling (numbering read in arXiv:2301.01564v1).
- E. De Giorgi, *Sulla differenziabilità e l'analiticità delle estremali degli integrali multipli regolari*, Mem. Accad. Sci. Torino. Cl. Sci. Fis. Mat. Nat. (3) 3 (1957), 25–43.
- J. Nash, *Continuity of solutions of parabolic and elliptic equations*, Amer. J. Math. 80 (1958), 931–954.
- J. Moser, *A new proof of De Giorgi's theorem concerning the regularity problem for elliptic differential equations*, Comm. Pure Appl. Math. 13 (1960), 457–468.
