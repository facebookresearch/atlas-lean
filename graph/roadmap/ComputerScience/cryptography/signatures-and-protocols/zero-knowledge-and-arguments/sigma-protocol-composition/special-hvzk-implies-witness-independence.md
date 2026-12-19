# Special honest-verifier zero knowledge implies witness independence

Let $\Pi$ be a [Sigma protocol](../../zero-knowledge-proofs/sigma-protocol.md) for a relation $R$ between statements $x$ and witnesses $w$, with a finite challenge set. Suppose $\Pi$ is special honest-verifier zero knowledge with a simulator $S$: it is [perfectly special honest-verifier zero knowledge](../../zero-knowledge-proofs/special-hvzk.md) with $S$, and for every statement $x$, whether or not it has a witness, and every challenge $e$, the simulator $S(x, e)$ outputs only pairs $(a, z)$ with $(a, e, z)$ an accepting conversation for $x$. Then $\Pi$ is [witness independent](witness-independence.md), at every fixed value of the system parameter if $\Pi$ uses one: against every adversary, which need not be efficient and may interact with several prover instances concurrently, the probability of each output is the same for every two witnesses of the same statement.

## Remarks

The source's claims beyond the statement above. Example 19.7 (Boneh and Shoup, version 0.6, p. 791) notes that the result applies to the protocol of [OR composition of Sigma protocols](or-composition.md), which is special honest-verifier zero knowledge, and to Okamoto's protocol. The source stresses that honest-verifier zero knowledge concerns only the honest verifier, while witness independence holds against every verifier, including computationally unbounded cheating ones (Section 19.8, p. 789).

## Depends on

- [A Sigma protocol](../../zero-knowledge-proofs/sigma-protocol.md)
- [Perfect special honest-verifier zero knowledge](../../zero-knowledge-proofs/special-hvzk.md)
- [Witness independence of a Sigma protocol](witness-independence.md)

## Proof depends on

- [The honest transcript for a fixed challenge](../../zero-knowledge-proofs/challenge-transcript.md): the proof compares, challenge by challenge, the honest commitment and response of each prover instance with the simulator's output.

## Sources

- D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6, January 2023, <https://crypto.stanford.edu/~dabo/cryptobook/BonehShoup_0_6.pdf>, Section 19.8.2, Theorem 19.21 and its proof, pp. 791–792, and Example 19.7, p. 791
- D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.4, September 2017, <https://crypto.stanford.edu/~dabo/cryptobook/BonehShoup_0_4.pdf>, Section 19.8.2, Theorem 19.20 and its proof, pp. 692–693, and Example 19.7, p. 692
