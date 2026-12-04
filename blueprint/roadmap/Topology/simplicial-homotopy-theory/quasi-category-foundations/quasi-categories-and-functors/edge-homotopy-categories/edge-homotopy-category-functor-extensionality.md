---
declaration: lemma
---

# Functors from the edge homotopy category are determined on edges

Let $V$ be a two-truncated quasi-category and $D$ an ordinary category.
Let $F,G:h_2V\to D$ be functors, with $q_x:F(\widehat x)=G(\widehat x)$ for
every $x\in V_0$. Write $\iota(q_x):F(\widehat x)\to G(\widehat x)$ for the
morphism induced by this object equality. If every edge $e\in E_V(x,y)$ satisfies

$$
F([e])=\iota(q_y)^{-1}\circ G([e])\circ\iota(q_x),
$$

then $F=G$.

## Proof sketch

Every object is a vertex wrapper and every morphism is an edge class.
The given object equalities and edge equations determine all values of the functors.

## Sources

- Mathlib at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [fixed source](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/AlgebraicTopology/Quasicategory/TwoTruncated.lean), SSet.Truncated.HomotopyCategory₂.functor_ext, source lines 445–457.
