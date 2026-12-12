# Leaf elimination for a projected join

Let $R_1,\ldots,R_n$ be the schemes of a connected acyclic database schema with $n\geq 1$, and let $X\subseteq\bigcup_{i=1}^n R_i$ be the set of requested attributes. Apply a [full reducer](../has-full-reducer.md) to a finite input instance, obtaining relations $I'_1,\ldots,I'_n$. Root a [join tree](../has-join-tree.md) at $R_1$ and initialize the relation at each node $R_k$ to $J_k=I'_k$.

For a nonroot node $R_k$ with parent $R_m$, let $T_k$ be its subtree in the original rooted tree. Let $X_k$ be the attributes of $X$ occurring in that subtree, and let $Z_k=R_k\cap R_m$. Process the tree from the leaves toward the root. To delete a current leaf $R_k$, replace its parent's relation by

$$
J_m \;\gets\; J_m \bowtie \pi_{X_k\cup Z_k}(J_k).
$$

Thus the child sends the requested attributes in its subtree and the attributes it shares with its parent. When only the root remains, return $\pi_X(J_1)$.

## Depends on

- [Characterizations of acyclic database schemas](../characterizations-of-acyclic-database-schemas.md)
- [Join tree](../has-join-tree.md)
- [Full semijoin reducer](../has-full-reducer.md)
- [Natural join](../../relational-algebra/join.md)
- [Projection of a relation](../../relational-algebra/project.md)

## Proof depends on

This is the update rule defining the procedure, not a correctness claim.

## Sources

- S. Abiteboul, R. Hull and V. Vianu, [*Foundations of Databases*](https://webdam.di.ens.fr/Alice/pdfs/all.pdf#page=136), Addison-Wesley, 1995, proof of Corollary 6.4.6, p. 134 (initialization and leaf-to-root update).
