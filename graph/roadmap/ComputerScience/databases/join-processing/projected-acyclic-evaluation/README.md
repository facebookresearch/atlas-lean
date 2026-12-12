# Projected acyclic query evaluation

[Yannakakis’ algorithm](../yannakakis-algorithm-for-acyclic-join-queries.md) computes a projection of an acyclic join in time polynomial in the sizes of the schema, the input and the projected output. After reducing the relations, it eliminates leaves of a join tree rather than forming the entire join before projecting.

- [Leaf elimination for a projected join](leaf-elimination.md): which attributes a child sends to its parent.
- [Subtree projection before leaf removal](subtree-projection.md): what the child's relation represents at that point.
- [Running-time obligation for projected prefix search](prefix-search-cost.md): a different approach, which tests partial answers rather than passing relations up the tree.

## Sources

- S. Abiteboul, R. Hull and V. Vianu, [*Foundations of Databases*](https://webdam.di.ens.fr/Alice/pdfs/all.pdf#page=136), Addison-Wesley, 1995, Corollary 6.4.6 and its proof, p. 134.
- G. Gottlob, N. Leone and F. Scarcello, [*Hypertree Decompositions and Tractable Queries*](https://arxiv.org/pdf/cs/9812022v1), §1.2(3), p. 2 (the acyclic result, credited to Yannakakis); Theorem 4.7, p. 17 (a supplied decomposition of fixed positive width).
