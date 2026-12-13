# Cousot–Halbwachs widening on convex polyhedra

Standard polyhedral widening drops every linear inequality of the first polyhedron not satisfied by the second (plus optionally constraints of the second that equivalently replace one constraint of the first), forming a sound widening operator that stabilizes in finitely many steps by bounding dimension growth and constraint count.

Let $P_1, P_2 \in \mathrm{Poly}_n(\mathbb{K})$ ($\mathbb{K} \in \{\mathbb{Q}, \mathbb{R}\}$) be [closed convex polyhedra](convex-polyhedra-double-description-domain.md) with $P_1 \subseteq P_2$. If $P_1 = \emptyset$, define $P_1 \mathbin{\nabla} P_2 = P_2$. Otherwise, fix minimal (irredundant) constraint systems $\mathcal{C}_1$ for $P_1$ and $\mathcal{C}_2$ for $P_2$, and define:

1. **Cousot–Halbwachs basic widening:** $P_1 \mathbin{\nabla}_0 P_2$ is the polyhedron defined by the constraint set

$$
\mathcal{C}'_1 = \{\beta \in \mathcal{C}_1 \mid P_2 \subseteq \{x \mid \beta(x)\}\},
$$

retaining every inequality of $\mathcal{C}_1$ satisfied by all of $P_2$.
2. **Standard (Halbwachs) widening:** $P_1 \mathbin{\nabla} P_2$ is the polyhedron defined by $\mathcal{C}'_1 \cup \mathcal{C}'_2$, where $\mathcal{C}'_2$ consists of every inequality $\gamma \in \mathcal{C}_2$ for which there exists $\beta \in \mathcal{C}_1$ such that replacing $\beta$ by $\gamma$ in $\mathcal{C}_1$ defines the same polyhedron $P_1$.

**Theorem.** Both $\nabla_0$ and $\nabla$ are sound [widening operators](../../static-analysis/widening-and-narrowing/operators.md) on $\mathrm{Poly}_n(\mathbb{K})$:

1. **Upper bound:** $P_1 \cup P_2 \subseteq P_1 \mathbin{\nabla} P_2 \subseteq P_1 \mathbin{\nabla}_0 P_2$, so every widened iterate over-approximates the convex hull $P_1 \sqcup P_2$.
2. **Finite ascending stabilization:** For any sequence $(P_k)_{k \in \mathbb{N}}$ in $\mathrm{Poly}_n(\mathbb{K})$, the ascending chain $Q_0 = P_0$, $Q_{k+1} = Q_k \mathbin{\nabla} (Q_k \sqcup P_{k+1})$ (and similarly for $\nabla_0$) stabilizes in finitely many steps.

The termination ranking function is the lexicographic pair $(n - \dim(Q_k),\, |\mathcal{C}(Q_k)|) \in \mathbb{N}^2$: whenever $Q_k \subsetneq Q_{k+1}$ with $Q_k \neq \emptyset$, either the affine dimension $\dim(Q_k)$ strictly increases (at most $n$ times) or $\dim(Q_{k+1}) = \dim(Q_k)$ and the number of minimal inequalities strictly decreases. Combined with [concretization-only soundness](../foundations-and-reduced-products/concretization-only-abstract-interpretation-soundness.md), widened polyhedral iteration yields sound linear loop invariants in finite time.

## Depends on

- [Convex polyhedra abstract domain and double description](convex-polyhedra-double-description-domain.md)
- [Widening and narrowing operators on a partial order](../../static-analysis/widening-and-narrowing/operators.md)
- [Concretization-only soundness of abstract interpretation](../foundations-and-reduced-products/concretization-only-abstract-interpretation-soundness.md)

## Proof depends on

- [Convex polyhedra abstract domain and double description](convex-polyhedra-double-description-domain.md)
- [Widening and narrowing operators on a partial order](../../static-analysis/widening-and-narrowing/operators.md)

## Sources

- P. Cousot and N. Halbwachs, "Automatic discovery of linear restraints among variables of a program", *Proceedings of the 5th ACM POPL*, 1978, pp. 84–96, Section 4.2, <https://doi.org/10.1145/512760.512770>
- R. Bagnara, P. M. Hill, E. Ricci, and E. Zaffanella, "Precise widening operators for convex polyhedra", *Science of Computer Programming* 58(1–2):28–56, 2005, Sections 2–3, <https://doi.org/10.1016/j.scico.2005.02.003>
