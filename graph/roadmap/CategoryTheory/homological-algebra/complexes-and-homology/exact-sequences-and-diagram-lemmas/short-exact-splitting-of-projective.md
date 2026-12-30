# A short exact sequence with projective last term splits

Let $A\xrightarrow{f}B\xrightarrow{g}P$ be a short exact sequence in a balanced preadditive category, meaning that a morphism which is both monic and epic is invertible. If $P$ is projective, there is a choice of splitting: morphisms $r:B\to A$ and $s:P\to B$ with

$$
r\circ f=\mathrm{id}_A,\qquad g\circ s=\mathrm{id}_P,\qquad f\circ r+s\circ g=\mathrm{id}_B.
$$

## Sources

- Mathlib, [`CategoryTheory.ShortComplex.ShortExact.splittingOfProjective`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Homology/ShortComplex/ShortExact.lean#L207-L213), [`CategoryTheory.ShortComplex.Splitting`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Homology/ShortComplex/Exact.lean#L485-L497) and [`CategoryTheory.Balanced`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Balanced.lean#L31-L32).
