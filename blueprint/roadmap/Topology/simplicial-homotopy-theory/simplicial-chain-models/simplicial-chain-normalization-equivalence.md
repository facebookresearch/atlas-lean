# The chain homotopy equivalence to normalized simplicial chains

Let $K$ be a simplicial set, $C$ a preadditive category with coproducts indexed by types in the simplex universe, and $R$ an object of $C$. There are maps p:C_*(K;R)→N*(K;R) and i:N*(K;R)→C_*(K;R), with pi=id, ip=P∞ and a chain homotopy from P∞ to the identity. They give the specified chain homotopy equivalence.

## Proof sketch

The splitting gives projection $p$ and inclusion $i$. Their composite on normalized chains is the identity. Their composite on the alternating-face complex is the Dold–Kan projector $P_∞$, chain homotopic to the identity.

## Sources

- The mathlib Community, mathlib4, exact pinned revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [source edition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/AlgebraicTopology/SimplicialSet/Homology/Nondegenerate.lean), SSet.homotopyEquivNormalizedChainComplex and its hom/inv lemmas.
