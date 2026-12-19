# Insecurity of the Fiat–Shamir paradigm

Goldwasser and Kalai gave a secure three-round public-coin identification scheme whose Fiat–Shamir signature scheme is insecure for every efficiently computable hash function family, so Fiat–Shamir cannot be instantiated generically.

**Theorem (Goldwasser–Kalai, 2003).** There is a three-round public-coin identification scheme, secure against impersonation under standard assumptions, such that for every efficiently computable function ensemble $\mathcal{H}$, the signature scheme obtained by the Fiat–Shamir transform with a randomly chosen $h \in \mathcal{H}$ in place of the verifier's challenge is existentially forgeable: there is a probabilistic polynomial-time adversary that, given only the public key and the description of $h$, outputs a valid signature on a message of its choice with non-negligible probability. In contrast, in the random oracle model the same transform yields a secure signature scheme.

## Expansion

Augment a secure identification protocol with a branch that lets the prover succeed if it can predict the verifier's challenge, certified by a succinct argument that the challenge equals the output of a short program on the first message. In the interactive protocol the random challenge is unpredictable, so the branch does not help; after Fiat–Shamir, the forger uses the hash function's description as the predicting program, so the branch always succeeds. A Kilian–Micali style argument system makes the certificate short and verifiable.

Key unstated prerequisites needed before this node is ready for formalization:

- Three-round public-coin identification schemes and the Fiat–Shamir transform.
- Succinct interactive arguments (CS proofs) for program evaluation.
- Existential unforgeability of signatures.

## Depends on

- [Fiat–Shamir signatures from Sigma protocols are EUF-CMA secure in the random oracle model](../../signatures-and-protocols/sigma-protocols-and-fiat-shamir/identification-and-fiat-shamir/fiat-shamir-signatures.md)
- [The random oracle model](the-random-oracle-model.md)

## Proof depends on

- [Fiat–Shamir signatures from Sigma protocols are EUF-CMA secure in the random oracle model](../../signatures-and-protocols/sigma-protocols-and-fiat-shamir/identification-and-fiat-shamir/fiat-shamir-signatures.md)
- [The random oracle model](the-random-oracle-model.md)

## Sources

- S. Goldwasser and Y. T. Kalai, "On the (In)security of the Fiat-Shamir paradigm", Proc. 44th IEEE FOCS (2003), 102–113, [https://doi.org/10.1109/sfcs.2003.1238185](https://doi.org/10.1109/sfcs.2003.1238185) (main theorem on the insecurity of the Fiat–Shamir paradigm).
