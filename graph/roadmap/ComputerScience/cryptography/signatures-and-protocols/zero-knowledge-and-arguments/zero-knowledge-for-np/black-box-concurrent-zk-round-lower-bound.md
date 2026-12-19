# Black-box concurrent zero knowledge needs almost logarithmically many rounds

Canetti, Kilian, Petrank and Rosen proved that concurrent zero knowledge with black-box simulation requires almost logarithmically many rounds for every language outside BPP.

**Theorem (Canetti–Kilian–Petrank–Rosen, 2001).** Let $L$ have an interactive proof (or argument) system with negligible soundness error that is concurrent zero knowledge with a black-box simulator: for every probabilistic polynomial-time verifier that interleaves polynomially many sessions with the prover in an arbitrary adaptive schedule, a single black-box simulator produces a computationally indistinguishable view. If the protocol has at most $k = o(\log n / \log \log n)$ rounds, where $n$ is the input length, then $L \in \mathrm{BPP}$.

## Expansion

Construct a recursive concurrent schedule of polynomially many sessions together with a cheating verifier that determines its messages by a hash of the transcript and aborts in a carefully chosen pattern. One shows that any black-box simulator running in polynomial time must, in some session, complete the protocol without having rewound the verifier past that session's critical message; that session's transcript is then an accepting conversation produced without knowledge of a witness, which yields a probabilistic polynomial-time decision procedure for $L$.

Key unstated prerequisites needed before this node is ready for formalization:

- Concurrent zero knowledge and black-box simulation.
- Recursive interleaving schedules and abort strategies.
- The Goldreich–Krawczyk technique for turning simulators into deciders.

## Depends on

- [Zero-knowledge interactive proofs](../zero-knowledge-interactive-proofs.md)
- [Auxiliary-input computational zero knowledge](../../commitment-schemes/commitments-and-zero-knowledge-for-np/auxiliary-input-zero-knowledge.md)

## Proof depends on

- [Auxiliary-input computational zero knowledge](../../commitment-schemes/commitments-and-zero-knowledge-for-np/auxiliary-input-zero-knowledge.md)

## Sources

- R. Canetti, J. Kilian, E. Petrank and A. Rosen, "Black-box concurrent zero-knowledge requires $\tilde{\Omega}(\log n)$ rounds", Proc. 33rd ACM STOC (2001), 570–579, [https://doi.org/10.1145/380752.380852](https://doi.org/10.1145/380752.380852) (main lower-bound theorem).
