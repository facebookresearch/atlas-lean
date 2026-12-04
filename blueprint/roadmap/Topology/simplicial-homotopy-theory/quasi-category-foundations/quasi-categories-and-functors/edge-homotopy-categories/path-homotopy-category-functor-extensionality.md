---
declaration: lemma
---

# Functors from the native path homotopy category are determined on edges

Let $V$ be any two-truncated simplicial set and $D$ an ordinary category.
Let $F,G:hV\to D$ be functors, with $q_x:F(x)=G(x)$ for every vertex regarded
as an object of $hV$. Write $\iota(q_x):F(x)\to G(x)$ for its induced equality
morphism. If every edge generator $j(e):x\to y$ satisfies

$$
F(j(e))=\iota(q_y)^{-1}\circ G(j(e))\circ\iota(q_x),
$$

then $F=G$. Taking $V=\operatorname{trunc}_2 C$ gives this criterion for functors from $hC$.

## Proof sketch

The quotient presentation of $hV$ supplies the natural isomorphism
determined by the object equality morphisms. Its naturality holds on edge
generators and extends along paths. These equality morphisms identify the
functors strictly.

## Sources

- Mathlib at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [fixed source](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/AlgebraicTopology/SimplicialSet/HomotopyCat.lean), SSet.Truncated.HomotopyCategory.functor_ext, source lines 445–457.
