# Concurrent zero knowledge with logarithmic round complexity

Prabhakaran, Rosen and Sahai showed that every NP language has a concurrent zero-knowledge proof with only slightly more than logarithmically many rounds, essentially matching the lower bound for black-box simulation.

**Theorem (Prabhakaran–Rosen–Sahai, 2002).** Assume statistically hiding commitment schemes exist (for instance, from collision-resistant hash functions). Let $k : \mathbb{N} \to \mathbb{N}$ be polynomial-time computable with $k(n) = \omega(\log n)$ and $k(n) \le n$. Then every language in NP has an interactive proof system with $O(k(n))$ rounds that is concurrent zero knowledge with black-box simulation: for every probabilistic polynomial-time verifier that runs polynomially many sessions with copies of the honest prover on common inputs in the language, under any scheduling of the messages chosen adaptively by the verifier, there is a black-box simulator running in expected polynomial time whose output is computationally indistinguishable from the verifier's view. The protocol consists of a preamble of $k(n)$ slots, in which the verifier commits to a challenge with a statistically hiding commitment and answers $k(n)$ challenges, followed by a constant-round proof. By the lower bound of Canetti, Kilian, Petrank and Rosen, no language outside BPP has a black-box concurrent zero-knowledge proof with $o(\log n/\log \log n)$ rounds.

## Expansion

The simulator is the recursive rewinding strategy of Kilian–Petrank, which partitions the schedule into blocks according to a binary tree and rewinds each block twice. The analysis shows that with $k(n) = \omega(\log n)$ slots per session, for every session there is, with overwhelming probability, a slot that the simulator rewinds without the rewinding interval containing too many nested session beginnings; in such a slot it obtains two answers that let it extract the verifier's committed challenge, after which it can complete the session's main proof. The statistically hiding commitment by the verifier keeps the protocol statistically sound, and the analysis bounds the total expected work by a polynomial through a counting argument over the tree.

Key unstated prerequisites needed before this node is ready for formalization:

- Concurrent zero knowledge with adaptive scheduling and black-box simulation in expected polynomial time.
- Statistically hiding and statistically binding commitments, and their roles for soundness and simulation.
- The Kilian–Petrank recursive rewinding simulator and its combinatorial analysis.

## Depends on

- [Zero-knowledge interactive proofs](../zero-knowledge-interactive-proofs.md)

## Proof depends on

- [Zero-knowledge interactive proofs](../zero-knowledge-interactive-proofs.md)
- [Goldreich–Micali–Wigderson: zero-knowledge proofs for NP from one-way functions](../../commitment-schemes/commitments-and-zero-knowledge-for-np/gmw-zero-knowledge-for-np.md)

## Sources

- M. Prabhakaran, A. Rosen and A. Sahai, "Concurrent zero knowledge with logarithmic round-complexity", Proc. 43rd IEEE FOCS (2002), 366–375, [https://doi.org/10.1109/sfcs.2002.1181961](https://doi.org/10.1109/sfcs.2002.1181961) (the main theorem on $\omega(\log n)$-round concurrent zero knowledge for NP and its analysis of the Kilian–Petrank simulator).
