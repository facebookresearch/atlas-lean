# State extraction from multi-opening Merkle commitments

Fix a polynomial `size` with
natural coefficients, so that the table length at security parameter `s` is exactly
`size.eval s` (hence nondecreasing in `s`), not merely polynomially bounded, and fix a
collision-resistant keyed node-hash family. A prover's random tape determines
one root and an arbitrary finite transcript of openings at adaptively chosen positions (no polynomial query-count hypothesis is needed for consistency or the collision reduction), possibly
from several runs using that same root. The explicit extractor returns one table agreeing with
every accepted opening, unless the explicit reduction finds a hash collision. The probability
of extraction failure is at most the reduction's collision-finding advantage and is negligible.

The size is fixed for each security parameter, as in Boneh and Shoup's authenticated data
structure over a table of fixed length. The claim applies in particular when
`MerkleTree.root (Function.curry (H.hash k)) (List.ofFn T₀) = some r` and the prover uses `r`.
An extracted table completes the
observed entries; unqueried entries are assigned the default. No recovery of unqueried values
or equality of this arbitrary completion's root with the claimed root is asserted.

The scan uses the existing two-opening collision reduction, based on
`MerkleTree.findCollisionAux_complete`; for a known committed table the corresponding
constructive inclusion-soundness result is `MerkleTree.verify_sound_findCollision`.
Its pair scan has quadratically many comparisons in the transcript length. Table extraction
scans the transcript once per position. The polynomial size and transcript bounds express the
finite efficient setting. As in the existing framework, `Admissible` is the caller's class of
efficient collision finders, and `hred` records admissibility of the prover followed by this
reduction; a query-count bound alone does not assert polynomial-time computation.

## Sources

- D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6, 2023, Section 8.9, Theorem 8.8 (position binding and its collision reduction); J. Kilian, *A Note on Efficient Zero-Knowledge Proofs and Arguments*, STOC 1992. The multi-opening consistency and transcript extraction formulation is the consequence of position binding stated here.
