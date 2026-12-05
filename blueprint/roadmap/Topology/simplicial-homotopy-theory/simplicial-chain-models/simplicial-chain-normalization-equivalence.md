# The chain homotopy equivalence to normalized simplicial chains

For arbitrary C,R,K as above there are native maps p:C_*(K;R)→N*(K;R) and i:N*(K;R)→C_*(K;R), with pi=id, ip=P∞ and a chain homotopy from P∞ to the identity. They give the specified chain homotopy equivalence.

## Proof sketch

Use SSet.homotopyEquivNormalizedChainComplex. Its forward and inverse maps are the exact toNormalizedChainComplex and fromNormalizedChainComplex maps. The splitting and Dold–Kan projection provide the homotopy; no new normalization proof or narrower coefficient variant is substituted.

## Depends on

- [Normalized simplicial chains with arbitrary coefficients](normalized-simplicial-chain-complex.md)

## Sources

- The mathlib Community, mathlib4, exact pinned revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [source edition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/AlgebraicTopology/SimplicialSet/Homology/Nondegenerate.lean), SSet.homotopyEquivNormalizedChainComplex and its hom/inv lemmas.
