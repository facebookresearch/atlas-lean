# The duplication-optimal reconciliations form an interval above the LCA reconciliation

Let $G$ be a rooted binary gene tree and $S$ a rooted binary species tree, with each leaf of $G$ labelled by a leaf of $S$. A [reconciliation](../../reconciliation-and-cophylogeny/gene-tree-reconciliation-and-gene-duplication/lcareconciliation/is-reconciliation.md) is a map $f : V(G) \to V(S)$ that is leaf-preserving and order-preserving, and reconciliations are partially ordered by $f' \preceq f$ if $f'(v) \le f(v)$ for every vertex $v$; the LCA reconciliation $M$ is the least element. By [the optimality of the LCA reconciliation](../../reconciliation-and-cophylogeny/gene-tree-reconciliation-and-gene-duplication/lcareconciliation/lca-optimal.md) (Wu and Zhang 2011, Corollary 4), $M$ has the minimum [gene duplication cost](../../reconciliation-and-cophylogeny/gene-tree-reconciliation-and-gene-duplication/lcareconciliation/gd.md) $\mathrm{gd}$, but duplication-optimal reconciliations need not be unique. Wu and Zhang (2011, Theorem 5) prove that there is a reconciliation $M^*$ such that a reconciliation $f$ has the minimum gene duplication cost if and only if $M \preceq f \preceq M^*$.

## Depends on

- [Is Reconciliation](../../reconciliation-and-cophylogeny/gene-tree-reconciliation-and-gene-duplication/lcareconciliation/is-reconciliation.md)
- [Gd](../../reconciliation-and-cophylogeny/gene-tree-reconciliation-and-gene-duplication/lcareconciliation/gd.md)
- [Optimality of the LCA reconciliation](../../reconciliation-and-cophylogeny/gene-tree-reconciliation-and-gene-duplication/lcareconciliation/lca-optimal.md)

## Proof depends on

- [Dup Indicator](../../reconciliation-and-cophylogeny/gene-tree-reconciliation-and-gene-duplication/lcareconciliation/dup-indicator.md)
- [Monotonicity of the costs](../../reconciliation-and-cophylogeny/gene-tree-reconciliation-and-gene-duplication/lcareconciliation/costs-lt-of-le.md)

## Expansion

- Define, for each vertex $u$ of $G$ and reconciliation $f$, $\delta_f(u)$ as the [duplication indicator](../../reconciliation-and-cophylogeny/gene-tree-reconciliation-and-gene-duplication/lcareconciliation/dup-indicator.md) of $f$ at $u$: $\delta_f(u)=1$ if a duplication event is associated with $u$ under $f$ (an internal vertex with $f(u)=f(u_1)$ or $f(u)=f(u_2)$, or whose paths in $S$ from $f(u)$ to $f(u_1)$ and to $f(u_2)$ share an edge) and $\delta_f(u)=0$ otherwise, so that $\mathrm{gd}(f)=\sum_u\delta_f(u)$ (Wu and Zhang, 2011, Methods, "Inference of gene duplications", pp. 3–4, and Results, "Gd-optimal reconciliations", p. 7).
- Define $M^*$, writing $p(u)$ for the parent of a non-root vertex $u$ of $G$: $M^*(u)=M(u)$ when $\delta_M(u)=0$, and, when $\delta_M(u)=1$, recursively from the root: $M^*(u)$ is the root of $S$ if $u$ is the root of $G$, $M^*(u)=M^*(p(u))$ if $\delta_M(p(u))=1$, and otherwise $M^*(u)$ is the largest vertex $s$ of $S$ with $M(u)\le s<M^*(p(u))$ (Wu and Zhang, 2011, Methods, "Basic notations", p. 2, and Results, "Gd-optimal reconciliations", p. 7).
- Prove that $M^*$ is well defined (Wu and Zhang, 2011, Results, "Gd-optimal reconciliations", p. 7, the paragraph after the construction of $M^*$).
- Prove that $M^*$ is leaf-preserving (Wu and Zhang, 2011, Results, "Gd-optimal reconciliations", p. 7, the paragraph after the construction of $M^*$).
- Prove that $M^*$ is order-preserving (stated without proof in Wu and Zhang, 2011, Results, "Gd-optimal reconciliations", p. 7, the paragraph after the construction of $M^*$).
- Prove that for an internal vertex $u$ of $G$ with children $u_1$ and $u_2$, $\delta_f(u)=0$ if and only if $f(u_1)\ne f(u)\ne f(u_2)$ and $\mathrm{lca}(f(u_1),f(u_2))=f(u)$ (Wu and Zhang, 2011, Results, "The monotonicity of the reconciliation costs", p. 5, Lemma 1 (ii)).
- Prove that if $\delta_f(u)=0$ for an internal vertex $u$ of $G$, then $f(u)=M(u)$ (Wu and Zhang, 2011, Results, "The monotonicity of the reconciliation costs", p. 5, Lemma 1 (v)).
- Prove that for distinct reconciliations $f'\preceq f$, $\mathrm{gd}(f')\le\mathrm{gd}(f)$, $\mathrm{gl}(f')<\mathrm{gl}(f)$ and $\mathrm{dc}(f')<\mathrm{dc}(f)$ ([Monotonicity of the costs](../../reconciliation-and-cophylogeny/gene-tree-reconciliation-and-gene-duplication/lcareconciliation/costs-lt-of-le.md)).
- Prove that for reconciliations $f'\preceq f$, $\delta_{f'}(u)\le\delta_f(u)$ for every vertex $u$ of $G$, with equality at every vertex if and only if $\mathrm{gd}(f')=\mathrm{gd}(f)$ (Wu and Zhang, 2011, Results, "The monotonicity of the reconciliation costs", pp. 5–6, Theorem 2).
- Prove that $\mathrm{gd}(M^*)=\mathrm{gd}(M)$ (Wu and Zhang, 2011, Results, "Gd-optimal reconciliations", p. 7, proof of Theorem 5).
- Prove that every reconciliation $f$ with $\mathrm{gd}(f)=\mathrm{gd}(M)$ satisfies $f\preceq M^*$ (Wu and Zhang, 2011, Results, "Gd-optimal reconciliations", p. 8, proof of Theorem 5).
2. The enumeration algorithms for nearly optimal reconciliations and their running times, as separate statements.

## Sources

- T. Wu and L. Zhang, Structural properties of the reconciliation space and their applications in enumerating nearly-optimal reconciliations between a gene tree and a species tree, BMC Bioinformatics 12 (Suppl. 9) (2011), S7, Theorem 2, Corollary 4 and Theorem 5. <https://doi.org/10.1186/1471-2105-12-s9-s7>
