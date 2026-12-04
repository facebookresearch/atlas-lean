---
declaration: def
---

# Constructing a functor from the edge homotopy category

Let $V$ be a two-truncated quasi-category and $D$ an ordinary category.
Suppose objects $a_x\in D$ are given for $x\in V_0$, with morphisms
$m(e):a_x\to a_y$ for $e\in E_V(x,y)$. Assume $m(s_0x)=1_{a_x}$ and
$m(g)\circ m(f)=m(h)$ for every composition triangle $(f,g,h)$.
These data define a functor $h_2V\to D$ sending $\widehat x$ to $a_x$ and
$[e]$ to $m(e)$.

## Sources

- Mathlib at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [fixed source](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/AlgebraicTopology/Quasicategory/TwoTruncated.lean), SSet.Truncated.HomotopyCategory₂.desc, source lines 430–442.
