# Constant-round zero-knowledge proofs for NP

Goldreich and Kahan constructed constant-round zero-knowledge interactive proofs, not just arguments, for every NP language, using two-round perfectly hiding commitments such as those from claw-free permutations.

**Theorem (Goldreich–Kahan, 1996).** Assume there exists a two-round perfectly hiding (and computationally binding) commitment scheme in which the receiver sends the first message, as follows for instance from claw-free permutation pairs (and hence from the hardness of factoring or of discrete logarithms). Then every language $L \in \mathrm{NP}$ has a constant-round (five-message) interactive proof system with perfect completeness and negligible soundness error against computationally unbounded provers that is computational zero knowledge, with an expected polynomial-time black-box simulator, with respect to every probabilistic polynomial-time verifier (including verifiers with auxiliary input).

## Expansion

Run many parallel copies of a three-move zero-knowledge proof for an NP-complete language (such as graph three-colouring), but have the verifier first commit to all its challenges using the perfectly hiding commitment, so the challenges are fixed before the prover's commitments yet hidden from the prover; soundness against unbounded provers holds because the commitment is perfectly hiding. The simulator obtains the verifier's decommitment by running it once with dummy prover commitments, then rewinds and prepares commitments it can open, using the computational binding of the verifier's commitment to argue that the verifier opens consistently; a careful analysis keeps the expected running time polynomial.

Key unstated prerequisites needed before this node is ready for formalization:

- Zero-knowledge interactive proofs and black-box simulation.
- Perfectly hiding commitments from claw-free permutations.
- Zero-knowledge proofs for NP-complete languages via commitments.

## Depends on

- [Zero-knowledge interactive proofs](../zero-knowledge-interactive-proofs.md)

## Proof depends on

- [Goldreich–Micali–Wigderson: zero-knowledge proofs for NP from one-way functions](../../commitment-schemes/commitments-and-zero-knowledge-for-np/gmw-zero-knowledge-for-np.md)
- [Zero-knowledge interactive proofs](../zero-knowledge-interactive-proofs.md)

## Sources

- O. Goldreich and A. Kahan, "How to construct constant-round zero-knowledge proof systems for NP", J. Cryptology 9(3) (1996), 167–189, [https://doi.org/10.1007/bf00208001](https://doi.org/10.1007/bf00208001) (main theorem on constant-round zero-knowledge proofs for NP).
