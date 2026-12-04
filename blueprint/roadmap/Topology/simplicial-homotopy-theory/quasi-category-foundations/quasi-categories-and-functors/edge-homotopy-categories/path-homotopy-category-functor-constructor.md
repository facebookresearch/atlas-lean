---
declaration: def
---

# Constructing a functor from the native path homotopy category

Let $V$ be any two-truncated simplicial set and $D$ an ordinary category.
Suppose objects $a_x\in D$ and morphisms $m(e):a_x\to a_y$ are given on vertices
and edges, with $m(s_0x)=1_{a_x}$ and $m(g)\circ m(f)=m(h)$ for every composition
triangle $(f,g,h)$. They define a functor $hV\to D$ with the specified object
and edge-generator values. For $V=\operatorname{trunc}_2 C$, this gives a functor
$hC\to D$.

## Sources

- Mathlib at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [fixed source](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/AlgebraicTopology/SimplicialSet/HomotopyCat.lean), SSet.Truncated.HomotopyCategory.lift, source lines 380–392.
