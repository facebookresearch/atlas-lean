# AND composition of Sigma protocols

Let $\Pi_0$ and $\Pi_1$ be [Sigma protocols](../../zero-knowledge-proofs/sigma-protocol.md) for relations $R_0$ and $R_1$, where $R_i$ relates statements $x_i$ to witnesses $w_i$, and suppose both use the same finite nonempty challenge set $\mathrm{Ch}$. The *AND relation* relates a pair of statements $(x_0, x_1)$ to a pair of witnesses $(w_0, w_1)$ exactly when $R_0(x_0, w_0)$ and $R_1(x_1, w_1)$ both hold; it is empty when $R_0$ or $R_1$ is. The *AND protocol* for it runs as follows. The prover, holding $(x_0, x_1)$ and $(w_0, w_1)$, draws coins $k_0$ for $\Pi_0$ and $k_1$ for $\Pi_1$ independently and sends the pair of commitments $(a_0, a_1)$ that $\Pi_0$ computes from $(x_0, w_0, k_0)$ and $\Pi_1$ from $(x_1, w_1, k_1)$; the verifier sends one uniformly random challenge $e \in \mathrm{Ch}$; the prover answers $e$ in both protocols, sending the pair of responses $(z_0, z_1)$; and the verifier accepts exactly when $(a_0, e, z_0)$ is an accepting conversation of $\Pi_0$ for $x_0$ and $(a_1, e, z_1)$ is an accepting conversation of $\Pi_1$ for $x_1$. Then:

1. If $\Pi_0$ and $\Pi_1$ are [complete](../../zero-knowledge-proofs/complete.md), so is the AND protocol.
2. If $\Pi_0$ and $\Pi_1$ are [specially sound](../../zero-knowledge-proofs/special-sound.md) with extractors $E_0$ and $E_1$, the AND protocol is specially sound with the extractor that, given $(x_0, x_1)$ and two accepting conversations $((a_0, a_1), e, (z_0, z_1))$ and $((a_0, a_1), e', (z'_0, z'_1))$ with $e \ne e'$, outputs the pair of witnesses that $E_0$ computes from $x_0$, $(a_0, e, z_0)$ and $(a_0, e', z'_0)$ and $E_1$ computes from $x_1$, $(a_1, e, z_1)$ and $(a_1, e', z'_1)$.
3. Call a Sigma protocol *special honest-verifier zero knowledge* with simulator $S$ when it is [perfectly special honest-verifier zero knowledge](../../zero-knowledge-proofs/special-hvzk.md) with $S$ and, for every statement $x$, whether or not it has a witness, and every challenge $e$, the simulator $S(x, e)$ outputs only pairs $(a, z)$ with $(a, e, z)$ an accepting conversation for $x$. If $\Pi_0$ and $\Pi_1$ are special honest-verifier zero knowledge with simulators $S_0$ and $S_1$, so is the AND protocol, with the simulator that on $((x_0, x_1), e)$ draws $(a_0, z_0)$ from $S_0(x_0, e)$ and, independently, $(a_1, z_1)$ from $S_1(x_1, e)$, and outputs $((a_0, a_1), (z_0, z_1))$. In particular, for every pair of statements and witnesses in the AND relation and every challenge $e$, this output has the distribution of the [honest commitment and response for the challenge $e$](../../zero-knowledge-proofs/challenge-transcript.md) of the AND protocol.

Extractors and simulators are arbitrary functions and distributions here, with no bound on their running time. With a single challenge ($\lvert \mathrm{Ch} \rvert = 1$) no two challenges differ, so special soundness holds for every protocol.

## Remarks

The source's claims beyond the statement above. The source's definitions ask the extractor to be an efficient deterministic algorithm and the simulator an efficient probabilistic one; the acceptance condition of item 3 is part of its definition of special honest-verifier zero knowledge, whose distribution condition draws the challenge uniformly, which for a finite challenge set is the same as asking it for every challenge (Boneh and Shoup, version 0.6, Definitions 19.4 and 19.5, pp. 773–774). Its proof sketch notes that the AND simulator relies on the simulators taking the challenge as an input, so that one challenge can be fed to both (p. 788).

Other pages state these related results: [OR composition of Sigma protocols](or-composition.md), and [AND, OR and parallel composition preserve efficient extraction and simulation](../../sigma-protocols-and-fiat-shamir/sigma-protocol-theory/sigma-composition-preserves-efficiency.md), which concerns efficient extractors and simulators and simulation with errors; the statement above, with exact simulation, does not establish those claims.

## Depends on

- [A Sigma protocol](../../zero-knowledge-proofs/sigma-protocol.md)
- [Completeness of a Sigma protocol](../../zero-knowledge-proofs/complete.md)
- [Special soundness of a Sigma protocol](../../zero-knowledge-proofs/special-sound.md)
- [Perfect special honest-verifier zero knowledge](../../zero-knowledge-proofs/special-hvzk.md)
- [The honest transcript for a fixed challenge](../../zero-knowledge-proofs/challenge-transcript.md)

## Proof depends on

None.

## Sources

- D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6, January 2023, <https://crypto.stanford.edu/~dabo/cryptobook/BonehShoup_0_6.pdf>, Section 19.7.1, relation (19.22), the protocol, Theorem 19.18 and its proof sketch, pp. 787–788
- D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.4, September 2017, <https://crypto.stanford.edu/~dabo/cryptobook/BonehShoup_0_4.pdf>, Section 19.7.1, Theorem 19.17 and its proof sketch, pp. 688–689, where the extraction property of item 2 is called knowledge soundness
