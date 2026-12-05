# The homology sequence of a pair with coefficients

For a pair (X,A) and any abelian G, the canonical maps give $…→H_n(A;G)→H_n(X;G)→H_n(X,A;G)→H_{n−1}(A;G)→…→H_0(X,A;G)→0$. The connecting map is the lift-and-boundary formula in the singular chain sequence.

## Proof sketch

Use the actual coefficient chain sequence 0→C_*(A;G)→C_*(X;G)→C_*(X,A;G)→0. It is degreewise split by the singular-simplex basis before tensoring with G, so it is short exact for every abelian G. Apply the existing generic abelian-category complex homology-sequence theorem to this coefficient sequence. For a relative cycle, lift its representative to C_n(X;G), take its boundary, and use the injective left chain map to obtain the unique cycle in C_{n−1}(A;G). This is the positive connecting formula; changes of lifts and boundaries give the same homology class. Maps of pairs and coefficient maps give maps of these short exact coefficient sequences, so generic connecting naturality preserves that actual formula. Negative homology vanishes and yields the ordinary relative H0 tail. The integral-only pair theorem is not used as an arbitrary-G theorem.

## Depends on

- [Relative singular homology with coefficients](../singular-chains-and-homology/relative-singular-homology-coefficients.md)
- [Singular homology functor](../../singular-homology-functor.md)

## Proof depends on

- [The coefficient chain and degreewise split tensor dictionary](../../cellular-homology-with-coefficients/coefficient-chain-tensor-dictionary.md)
- [The generic complex homology exact sequence](../../../../../CategoryTheory/homological-algebra/complexes-and-homology/long-exact-homology-sequence.md)

## Sources

- Allen Hatcher, Algebraic Topology, Cambridge University Press, 2002 — [source edition](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Theorem 2.16 and pair sequence, §2.1; coefficient version in §2.2.

- The mathlib Community, mathlib4 at pinned revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [full generic complex-LES source](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Homology/HomologySequenceLemmas.lean), HomologicalComplex.HomologySequence.composableArrows₅_exact and connecting naturality for an arbitrary abelian category and complex shape.
