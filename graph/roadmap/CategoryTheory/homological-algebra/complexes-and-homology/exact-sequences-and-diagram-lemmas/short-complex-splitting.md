# Splittings of short complexes

Let $A\xrightarrow{f}B\xrightarrow{g}C$ be a short complex in a preadditive category, so $g\circ f=0$. A splitting consists of morphisms $r:B\to A$ and $s:C\to B$ satisfying

$$
r\circ f=\mathrm{id}_A,\qquad g\circ s=\mathrm{id}_C,\qquad f\circ r+s\circ g=\mathrm{id}_B.
$$

## Sources

- Mathlib, [`CategoryTheory.ShortComplex.Splitting`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Homology/ShortComplex/Exact.lean#L485-L497).
