# Convex polyhedra abstract domain and double description

The Cousot–Halbwachs convex polyhedra abstract domain represents arbitrary conjunctions of linear inequalities over $n$ numerical variables using a dual constraint-and-generator (double description) representation supporting meet, polyhedral hull, projection, and affine assignments.

Let $\mathbb{K} \in \{\mathbb{Q}, \mathbb{R}\}$ and $n \in \mathbb{N}$. The *convex polyhedra abstract domain* $\mathrm{Poly}_n(\mathbb{K})$ is the set of all closed convex [H-polyhedra](../../../../Combinatorics/polytopes-simplicial-complexes/polyhedral-combinatorics-and-linear-programming/polyhedral-cone-and-recession-cone.md) in $\mathbb{K}^n$ (including $\bot = \emptyset$ and $\top = \mathbb{K}^n$), ordered by set inclusion $\subseteq$.

By the [Minkowski–Weyl decomposition theorem](../../../../Combinatorics/polytopes-simplicial-complexes/polyhedral-combinatorics-and-linear-programming/minkowski-weyl-polyhedron-decomposition.md), every nonempty $P \in \mathrm{Poly}_n(\mathbb{K})$ admits a *double description* $(\mathcal{C}, \mathcal{G})$ consisting of:

1. **Constraint representation ($\mathcal{C}$):** a finite system of linear inequalities $A x \le b$ ($A \in \mathbb{K}^{m \times n}$, $b \in \mathbb{K}^m$) with $P = \{x \in \mathbb{K}^n \mid A x \le b\}$;
2. **Generator frame ($\mathcal{G} = (V, R, L)$):** finite sets of generating points $V \subset \mathbb{K}^n$ (nonempty for $P \neq \emptyset$; the vertices of $P$ for a minimal frame of a pointed polyhedron), rays $R \subset \mathbb{K}^n$, and lines $L \subset \mathbb{K}^n$ such that

$$
P = \mathrm{conv}(V) + \mathrm{cone}(R) + \mathrm{span}(L).
$$

Under this representation, $\mathrm{Poly}_n(\mathbb{K})$ is a lattice (not complete for $n \ge 2$ over $\mathbb{R}$, and already not complete for $n \ge 1$ over $\mathbb{Q}$) in which meet is constraint conjunction ($P_1 \sqcap P_2 = P_1 \cap P_2$, computed on $\mathcal{C}_1 \cup \mathcal{C}_2$), join is the topological closure of the convex hull ($P_1 \sqcup P_2 = \overline{\mathrm{conv}(P_1 \cup P_2)}$, computed from $(V_1 \cup V_2,\, R_1 \cup R_2,\, L_1 \cup L_2)$), and exact affine image $x \mapsto M x + d$ transforms generators directly via $(M V + d,\, M R,\, M L)$.

## Depends on

- [Polyhedral cones, H-polyhedra, and recession cones](../../../../Combinatorics/polytopes-simplicial-complexes/polyhedral-combinatorics-and-linear-programming/polyhedral-cone-and-recession-cone.md)
- [Minkowski–Weyl decomposition theorem for polyhedra](../../../../Combinatorics/polytopes-simplicial-complexes/polyhedral-combinatorics-and-linear-programming/minkowski-weyl-polyhedron-decomposition.md)

## Proof depends on

- [Minkowski–Weyl decomposition theorem for polyhedra](../../../../Combinatorics/polytopes-simplicial-complexes/polyhedral-combinatorics-and-linear-programming/minkowski-weyl-polyhedron-decomposition.md)

## Sources

- P. Cousot and N. Halbwachs, "Automatic discovery of linear restraints among variables of a program", *Proceedings of the 5th ACM POPL*, 1978, pp. 84–96, Sections 2–3, <https://doi.org/10.1145/512760.512770>
- N. Halbwachs, Y.-E. Proy, and P. Roumanoff, "Verification of real-time systems using linear relation analysis", *Formal Methods in System Design* 11(2):157–185, 1997, Section 2, <https://doi.org/10.1023/A:1008678014487>
