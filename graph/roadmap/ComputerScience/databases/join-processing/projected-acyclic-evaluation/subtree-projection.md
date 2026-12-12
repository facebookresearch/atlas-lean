# Subtree projection before leaf removal

Consider [leaf elimination for a projected join](leaf-elimination.md) on a connected acyclic schema with requested attributes $X$, reduced relations $I'_1,\ldots,I'_n$ and a join tree rooted at $R_1$. Let $R_k$ be a nonroot node that has children in the original tree, $T_k$ its original subtree, and $X_k$ the attributes of $X$ occurring in $T_k$. Immediately before $R_k$ is deleted, its current relation $J_k$ is

$$
J_k = \pi_{X_k\cup R_k}\!\left(\mathop{\bowtie}_{R_\ell\in T_k} I'_\ell\right).
$$

The relation at the node therefore retains its whole scheme $R_k$. It is the subsequent message to the parent, not this relation, that projects onto $X_k$ together with the shared attributes.

## Depends on

- [Leaf elimination for a projected join](leaf-elimination.md)
- [Full natural join](../full-join.md)
- [Projection of a relation](../../relational-algebra/project.md)

## Proof depends on

- [Characterizations of acyclic database schemas](../characterizations-of-acyclic-database-schemas.md): the source uses the join-tree characterization and a full reducer, then obtains the displayed identity by induction on the leaf removals.

## Sources

- S. Abiteboul, R. Hull and V. Vianu, [*Foundations of Databases*](https://webdam.di.ens.fr/Alice/pdfs/all.pdf#page=136), Addison-Wesley, 1995, proof of Corollary 6.4.6, p. 134 (the identity immediately before deletion of a nonleaf node).
