# Nonexistence of a Galois connection for convex polyhedra

In dimension $n \ge 2$, the closed convex polyhedra domain admits no best abstraction function forming a Galois connection with the concrete powerset, because smoothly curved sets such as the Euclidean unit disk have no least enclosing polyhedron.

Let $n \ge 2$ and let $\gamma : \mathrm{Poly}_n(\mathbb{R}) \to \mathcal{P}(\mathbb{R}^n)$ be the inclusion concretization of the [convex polyhedra abstract domain](convex-polyhedra-double-description-domain.md) (the same nonexistence holds for $\mathrm{Poly}_n(\mathbb{Q})$ into $\mathcal{P}(\mathbb{Q}^n)$, which already fails at $n = 1$). There exists no map $\alpha : \mathcal{P}(\mathbb{R}^n) \to \mathrm{Poly}_n(\mathbb{R})$ such that $(\alpha, \gamma)$ is a [Galois connection](../../static-analysis/sound-optimal-and-complete-abstractions/sound-optimal-and-complete-abstractions.md).

**Witness.** Embed the closed planar unit disk in the coordinate plane $E_2 = \mathbb{R}^2 \times \{0\}^{n-2}$:

$$
B = \bigl\{(x_1, x_2, 0, \dots, 0) \in \mathbb{R}^n \mid x_1^2 + x_2^2 \le 1\bigr\}
$$

(or $B \cap \mathbb{Q}^n$ over $\mathbb{Q}$). For any enclosing closed polyhedron $P \in \mathrm{Poly}_n(\mathbb{R})$ with $B \subseteq P$, its planar slice $P \cap E_2$ is a closed convex polygon in $E_2$ defined by finitely many linear inequalities, so the relative boundary of $P \cap E_2$ inside $E_2$ meets the unit circle $\{x_1^2 + x_2^2 = 1\} \times \{0\}^{n-2}$ in at most finitely many tangent points. Pick any unit vector $u = (\cos\theta, \sin\theta, 0, \dots, 0) \in E_2$ outside those tangent points (or a rational point on the unit circle over $\mathbb{Q}$); the halfspace $H_u = \{x \in \mathbb{R}^n \mid u \cdot x \le 1\}$ contains $B$, and $P \cap H_u \in \mathrm{Poly}_n(\mathbb{R})$ strictly refines $P$ ($B \subseteq P \cap H_u \subsetneq P$). Hence $\{P \in \mathrm{Poly}_n(\mathbb{R}) \mid B \subseteq P\}$ has no least element, so $\alpha(B)$ cannot exist.

In contrast, for $n = 1$ over $\mathbb{R}$, $\mathrm{Poly}_1(\mathbb{R})$ is the complete lattice of closed real intervals, which forms a Galois insertion (whereas over $\mathbb{Q}$, $\mathrm{Poly}_1(\mathbb{Q})$ is already incomplete). For $n \ge 2$ over $\mathbb{R}$ (and all $n \ge 1$ over $\mathbb{Q}$), soundness of polyhedral analysis relies on [concretization-only soundness](../foundations-and-reduced-products/concretization-only-abstract-interpretation-soundness.md).

## Depends on

- [Convex polyhedra abstract domain and double description](convex-polyhedra-double-description-domain.md)
- [Concretization-only soundness of abstract interpretation](../foundations-and-reduced-products/concretization-only-abstract-interpretation-soundness.md)
- [Sound, optimal and complete abstractions](../../static-analysis/sound-optimal-and-complete-abstractions/sound-optimal-and-complete-abstractions.md)

## Proof depends on

- [Convex polyhedra abstract domain and double description](convex-polyhedra-double-description-domain.md)
- [Concretization-only soundness of abstract interpretation](../foundations-and-reduced-products/concretization-only-abstract-interpretation-soundness.md)

## Sources

- P. Cousot and N. Halbwachs, "Automatic discovery of linear restraints among variables of a program", *Proceedings of the 5th ACM POPL*, 1978, pp. 84–96, Section 4.1, <https://doi.org/10.1145/512760.512770>
- P. Cousot and R. Cousot, "Abstract interpretation frameworks", *Journal of Logic and Computation* 2(4):511–547, 1992, Section 4.3, <https://doi.org/10.1093/logcom/2.4.511>
