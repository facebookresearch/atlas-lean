# OR composition of Sigma protocols

Let $\Pi_0$ and $\Pi_1$ be [Sigma protocols](../../zero-knowledge-proofs/sigma-protocol.md) for relations $R_0$ and $R_1$ between statements and witnesses, and suppose both use the same challenge set $\mathrm{Ch} = \{0, 1\}^n$ of bit strings of one length $n \ge 0$, with $\oplus$ the bitwise exclusive or. Suppose both are *special honest-verifier zero knowledge* with simulators $S_0$ and $S_1$: each $\Pi_i$ is [perfectly special honest-verifier zero knowledge](../../zero-knowledge-proofs/special-hvzk.md) with $S_i$, and for every statement $x$, whether or not it has a witness, and every challenge $e$, the simulator $S_i(x, e)$ outputs only pairs $(a, z)$ with $(a, e, z)$ an accepting conversation of $\Pi_i$ for $x$.

The *OR relation* relates a pair of statements $(x_0, x_1)$ to a witness $(b, w)$, made of a bit $b \in \{0, 1\}$ and a witness $w$ of $\Pi_b$, exactly when $R_b(x_b, w)$ holds. The *OR protocol* for it runs as follows, for a prover holding $(x_0, x_1)$ and $(b, w)$, with $d = 1 - b$:

1. For the other branch $d$, whether or not it knows a witness for $x_d$, the prover draws a uniformly random $e_d \in \mathrm{Ch}$ and a pair $(a_d, z_d)$ from $S_d(x_d, e_d)$, so that $(a_d, e_d, z_d)$ is an accepting conversation for $x_d$ by the premise above. It also draws coins $k$ for $\Pi_b$, computes the commitment $a_b$ of $\Pi_b$ from $(x_b, w, k)$, and sends $(a_0, a_1)$.
2. The verifier sends a uniformly random challenge $e \in \mathrm{Ch}$.
3. The prover sets $e_b = e \oplus e_d$, computes the response $z_b$ of $\Pi_b$ to the challenge $e_b$ from $(x_b, w, k)$, and sends $(e_0, z_0, z_1)$.
4. The verifier sets $e_1 = e \oplus e_0$ and accepts exactly when $(a_0, e_0, z_0)$ is an accepting conversation of $\Pi_0$ for $x_0$ and $(a_1, e_1, z_1)$ is an accepting conversation of $\Pi_1$ for $x_1$.

Then:

- If $\Pi_0$ and $\Pi_1$ are [complete](../../zero-knowledge-proofs/complete.md), so is the OR protocol.
- The OR protocol is special honest-verifier zero knowledge, in the sense above, with the simulator that on $((x_0, x_1), e)$ draws a uniformly random $e_0 \in \mathrm{Ch}$, sets $e_1 = e \oplus e_0$, draws $(a_0, z_0)$ from $S_0(x_0, e_0)$ and, independently, $(a_1, z_1)$ from $S_1(x_1, e_1)$, and outputs $((a_0, a_1), (e_0, z_0, z_1))$. In particular, for every pair of statements and witness in the OR relation and every challenge $e$, this output has the distribution of the [honest commitment and response for the challenge $e$](../../zero-knowledge-proofs/challenge-transcript.md) of the OR protocol.
- If $\Pi_0$ and $\Pi_1$ are moreover [specially sound](../../zero-knowledge-proofs/special-sound.md) with extractors $E_0$ and $E_1$, the OR protocol is specially sound with the following extractor. Given $(x_0, x_1)$ and two accepting conversations $((a_0, a_1), e, (e_0, z_0, z_1))$ and $((a_0, a_1), e', (e'_0, z'_0, z'_1))$ with $e \ne e'$, let $e_1 = e \oplus e_0$ and $e'_1 = e' \oplus e'_0$, so that $e_0 \ne e'_0$ or $e_1 \ne e'_1$. If $e_0 \ne e'_0$, it outputs the bit $0$ with the witness that $E_0$ computes from $x_0$, $(a_0, e_0, z_0)$ and $(a_0, e'_0, z'_0)$; otherwise it outputs the bit $1$ with the witness that $E_1$ computes from $x_1$, $(a_1, e_1, z_1)$ and $(a_1, e'_1, z'_1)$.

The OR relation holds for $(x_0, x_1)$ as soon as one of the two statements has a witness, and a prover may hold a witness of either one when both do. Extractors and simulators are arbitrary functions and distributions here, with no bound on their running time. For $n = 0$ there is a single challenge, and special soundness holds for every protocol.

## Remarks

The source's claims beyond the statement above. The source's definitions ask the extractor to be an efficient deterministic algorithm and the simulator an efficient probabilistic one, and its definition of special honest-verifier zero knowledge draws the challenge uniformly in the distribution condition, which for a finite challenge set is the same as asking it for every challenge (Boneh and Shoup, version 0.6, Definitions 19.4 and 19.5, pp. 773–774). The protocol is meant to reveal nothing beyond the claim, in particular not which of the two statements the prover holds a witness for (Section 19.7.2, p. 788), and its proof sketch notes that completeness uses the condition that the simulators always output accepting conversations (p. 789). Example 19.7 (p. 791) notes that the OR protocol is witness independent, by the result on [special honest-verifier zero knowledge and witness independence](special-hvzk-implies-witness-independence.md). Damgård (Section 4, Theorem 2 and its proof) gives the construction for two statements of one Sigma protocol, the prover sending both $e_0$ and $e_1$ and the verifier checking that $e_0 \oplus e_1 = e$, and shows that for every verifier, including one that does not follow the protocol, the distribution of conversations does not depend on which of the two statements the prover's witness belongs to; his notes (Section 12) credit the OR construction to Cramer, Damgård and Schoenmakers. Their Section 4 builds witness indistinguishable proofs of knowledge in which the prover shows that it knows witnesses for a qualified set, under a monotone access structure, of several statements, under conditions that differ between its two theorems: Theorem 8 starts from a three-round public-coin honest-verifier zero-knowledge proof of knowledge with special soundness and a smooth secret sharing scheme for the dual access structure, and Theorem 9 from a special honest-verifier zero-knowledge one and a semi-smooth scheme. The OR protocol is the one-out-of-two case, and the remark after the proof of Theorem 8 notes that different proofs of knowledge can be combined in place of several instances of one. Corollary 13 and the paragraph after it give the case of one statement out of two: a 2-out-of-2 sharing by exclusive or, so the prover answers two challenges whose exclusive or is the verifier's challenge, and sends only one of them, since the verifier computes the other.

Other pages state these related results: [AND composition of Sigma protocols](and-composition.md), and [AND, OR and parallel composition preserve efficient extraction and simulation](../../sigma-protocols-and-fiat-shamir/sigma-protocol-theory/sigma-composition-preserves-efficiency.md), which concerns efficient extractors and simulators, finite abelian groups of challenges and simulation with errors; the statement above, for challenges in $\{0, 1\}^n$ under exclusive or and exact simulation, does not establish those claims.

## Depends on

- [A Sigma protocol](../../zero-knowledge-proofs/sigma-protocol.md)
- [Completeness of a Sigma protocol](../../zero-knowledge-proofs/complete.md)
- [Special soundness of a Sigma protocol](../../zero-knowledge-proofs/special-sound.md)
- [Perfect special honest-verifier zero knowledge](../../zero-knowledge-proofs/special-hvzk.md)
- [The honest transcript for a fixed challenge](../../zero-knowledge-proofs/challenge-transcript.md)

## Proof depends on

None.

## Sources

- D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6, January 2023, <https://crypto.stanford.edu/~dabo/cryptobook/BonehShoup_0_6.pdf>, Section 19.7.2, relation (19.23), the protocol, Theorem 19.19 and its proof sketch, pp. 788–789, and Example 19.7, p. 791
- D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.4, September 2017, <https://crypto.stanford.edu/~dabo/cryptobook/BonehShoup_0_4.pdf>, Section 19.7.2, Theorem 19.18 and its proof sketch, pp. 689–690, where the extraction property of the last item is called knowledge soundness
- I. Damgård, *On Σ-protocols*, lecture notes, Aarhus University, 2010, <https://www.cs.au.dk/~ivan/Sigma.pdf>, Section 4, Theorem 2 and its proof, and Section 12
- Original construction, in its one-out-of-two case: R. Cramer, I. Damgård and B. Schoenmakers, "Proofs of partial knowledge and simplified design of witness hiding protocols", *CRYPTO 1994*, LNCS 839, Springer, 1994, pp. 174–187, <https://www.win.tue.nl/~berry/papers/crypto94.pdf>, Section 4, Theorems 8 and 9, the remark after the proof of Theorem 8, and Corollary 13 with the paragraph after it
