# Systems of linear relations for module generators

Let $A$ be a ring. A system of module relations over $A$ consists of a set $G$ of generator indices, a set $J$ of relation indices, and for each $j\in J$ a finitely supported coefficient function $c_j:G\to A$. The intended equation is $\sum_{g\in G}c_j(g)e_g=0$ for formal generators $e_g$. The two index sets can lie in different universes and neither is required to be finite.

## Idea

For example, two generators $e_1,e_2$ and the single row $(2,-1)$ over the integers prescribe $2e_1-e_2=0$. Giving the row is relation data; it does not yet choose an ambient module or any particular vectors solving the equation.

Source: Mathlib, [`Module.Relations`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Module/Presentation/Basic.lean#L51 "Module.Relations").

## Statements

- [Systems of linear relations for module generators](statement.md)
- [Adding rows for images under a linear map](adding-rows-for-images-under-a-linear-map.md) — This constructs new relation data by adjoining rows to an existing system.
- [Direct sums of systems of module relations](direct-sums-of-systems-of-module-relations.md) — This tags generators and relations to keep independent systems separate.
- [Changing a module presentation to the smaller scalar ring](changing-a-module-presentation-to-the-smaller-sc.md) — This explains what additional rows are needed to use a presentation after restricting scalars.
- [Relation rows that record the operations of a module](relation-rows-that-record-the-operations-of-a-mo.md) — This exhibits explicit finitely supported rows without first choosing a basis.
- [Relation rows for a tensor product of systems](relation-rows-for-a-tensor-product-of-systems.md) — This combines two input systems by pairing a relation on one side with a generator on the other.
