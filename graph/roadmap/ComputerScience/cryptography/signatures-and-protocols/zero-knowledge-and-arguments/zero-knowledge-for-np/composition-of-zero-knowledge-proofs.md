# On the composition of zero-knowledge proof systems

Goldreich and Krawczyk proved that zero knowledge is not closed under parallel composition, and that three-round or constant-round public-coin proofs with black-box simulators exist only for languages in BPP.

**Theorem (Goldreich–Krawczyk, 1996).** (a) Assuming one-way functions exist, there are two zero-knowledge interactive proof systems whose parallel composition is not zero knowledge. (b) If a language $L$ has a three-round interactive proof (or argument) with negligible soundness error that is zero knowledge with a black-box simulator, then $L \in \mathrm{BPP}$. (c) If $L$ has a constant-round public-coin interactive proof (or argument) with negligible soundness error that is zero knowledge with a black-box simulator, then $L \in \mathrm{BPP}$. In particular, the parallel repetition of three-move zero-knowledge protocols with negligible soundness error is not black-box zero knowledge unless $\mathrm{NP} \subseteq \mathrm{BPP}$.

## Expansion

For (b) and (c), consider a cheating verifier that computes its messages by applying a pseudorandom (or random) function to the transcript so far. A black-box simulator for this verifier must produce accepting transcripts, and running the simulator with a truly random function as the verifier yields an algorithm that, on inputs outside $L$, would also produce accepting transcripts, contradicting soundness; on inputs in $L$ it succeeds, so it decides $L$ in probabilistic polynomial time. For (a), compose two protocols each of which leaks a value useful to the other only when run in parallel.

Key unstated prerequisites needed before this node is ready for formalization:

- Zero-knowledge proofs and black-box simulation.
- Pseudorandom functions used to derandomize cheating verifiers.
- Parallel composition of interactive proofs.

## Depends on

- [Zero-knowledge interactive proofs](../zero-knowledge-interactive-proofs.md)
- [Auxiliary-input computational zero knowledge](../../commitment-schemes/commitments-and-zero-knowledge-for-np/auxiliary-input-zero-knowledge.md)

## Proof depends on

- [Auxiliary-input computational zero knowledge](../../commitment-schemes/commitments-and-zero-knowledge-for-np/auxiliary-input-zero-knowledge.md)

## Sources

- O. Goldreich and H. Krawczyk, "On the Composition of Zero-Knowledge Proof Systems", SIAM J. Comput. 25(1) (1996), 169–192, [https://doi.org/10.1137/s0097539791220688](https://doi.org/10.1137/s0097539791220688) (main theorems on parallel composition and three-round or public-coin protocols).
