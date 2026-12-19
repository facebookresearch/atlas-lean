# Relation rows for a tensor product of systems

Let $A$ be a commutative ring. Given systems of relations over $A$ with generator sets $G,H$ and relation sets $J,K$, their tensor system has generator set $G\times H$ and relation set $(J\times H)\sqcup(G\times K)$. A row indexed by $(j,h)$ places the coefficients of row $j$ on the generators $(g,h)$ and zero elsewhere. A row indexed by $(g,k)$ places row $k$ on the generators $(g,h)$ with that fixed $g$, with zero coefficients elsewhere.

Source: Mathlib, [`Module.Relations.tensor`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Module/Presentation/Tensor.lean#L34 "Module.Relations.tensor").
