# Constant-Round Concurrent Zero Knowledge Without Setup

Does every language in NP have a constant-round interactive argument that is concurrent zero knowledge in the plain model with security based only on one-way functions, and is there a constant-round concurrent zero-knowledge proof system for NP with unconditional soundness?

**Question.** Let $L\in\mathsf{NP}$ with witness relation $R_L$. A protocol $(P,V)$ with a constant number $r$ of rounds is an interactive argument for $L$ if it is complete and every probabilistic polynomial-time cheating prover makes $V$ accept $x\notin L$ with negligible probability; it is a proof if this holds for unbounded cheating provers. It is concurrent zero knowledge if for every probabilistic polynomial-time verifier $V^{*}$ that interacts with polynomially many sessions of $P(x_i,w_i)$, with $(x_i,w_i)\in R_L$, under any interleaving of messages that $V^{*}$ chooses adaptively, there is a probabilistic polynomial-time simulator whose output, given only the $x_i$, is computationally indistinguishable from the view of $V^{*}$. In the plain model there is no trusted setup, no common reference string and no timing assumption. Two questions:

1. Is there, for every $L\in\mathsf{NP}$, a constant-round concurrent zero-knowledge argument in the plain model assuming only the existence of one-way functions (or of collision-resistant hash functions)?
2. Is there, for every $L\in\mathsf{NP}$, a constant-round concurrent zero-knowledge proof (with statistical soundness) in the plain model under any standard assumption?

## Depends on

- [Zero-knowledge interactive proofs](../../../signatures-and-protocols/zero-knowledge-and-arguments/zero-knowledge-interactive-proofs.md)

## Proof depends on

None.

## What would settle it

A protocol of the stated kind, with a non-black-box simulator (required by the result of Canetti, Kilian, Petrank and Rosen), settles the corresponding question positively. A negative answer would be an impossibility result covering non-black-box simulation under the stated assumptions, for example a proof that constant-round concurrent zero-knowledge proofs for NP imply a collapse such as NP $\subseteq$ BPP.

## Status

As of 2026-12-12, the cited sources pose this as an open question in the versions cited; this page does not certify its present status. Concurrent zero knowledge was introduced by Dwork, Naor and Sahai. Canetti, Kilian, Petrank and Rosen show that protocols proved concurrent zero knowledge by black-box simulation need $\widetilde{\Omega}(\log n)$ rounds for languages outside BPP, and Prabhakaran, Rosen and Sahai match this with $\widetilde{O}(\log n)$-round black-box protocols. Chung, Lin and Pass give a constant-round concurrent zero-knowledge protocol for NP assuming collision-resistant hash functions, one-way permutations and indistinguishability obfuscation for P/poly with slightly super-polynomial security; this is not a construction from one-way functions alone.

## Sources

- R. Canetti, J. Kilian, E. Petrank and A. Rosen, "Black-box concurrent zero-knowledge requires (almost) logarithmically many rounds", *SIAM Journal on Computing* 32(1) (2002), [doi:10.1137/S0097539701392949](https://doi.org/10.1137/S0097539701392949).
- K.-M. Chung, H. Lin and R. Pass, "Constant-round concurrent zero-knowledge from indistinguishability obfuscation", CRYPTO 2015, [doi:10.1007/978-3-662-47989-6_14](https://doi.org/10.1007/978-3-662-47989-6_14).
- C. Dwork, M. Naor and A. Sahai, "Concurrent zero-knowledge", *Journal of the ACM* 51(6) (2004).
- M. Prabhakaran, A. Rosen and A. Sahai, "Concurrent zero knowledge with logarithmic round-complexity", FOCS 2002.
