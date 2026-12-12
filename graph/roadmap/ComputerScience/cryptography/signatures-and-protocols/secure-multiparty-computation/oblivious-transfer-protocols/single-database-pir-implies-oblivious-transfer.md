# Single-database PIR implies oblivious transfer

Di Crescenzo, Malkin and Ostrovsky proved that any non-trivial single-server computational private information retrieval scheme implies oblivious transfer, and hence general secure computation.

**Theorem (Di Crescenzo–Malkin–Ostrovsky, 2000).** Suppose there is a single-server computational private information retrieval scheme for $n$-bit databases in which the total communication is less than $n$ bits for all sufficiently large $n$ (non-trivial), and the server's view hides the retrieved index computationally. Then $1$-out-of-$2$ oblivious transfer secure against semi-honest adversaries exists; moreover, under the same hypothesis, oblivious transfer secure against malicious adversaries exists via standard compilers. Consequently, by the completeness of oblivious transfer, every polynomial-time two-party function can be computed securely.

## Expansion

Non-triviality implies that the PIR answer cannot determine the whole database, so a run of the scheme on a random database leaves the user with substantial uncertainty about the bits it did not retrieve. Combining this with the user's privacy against the server and hashing (to extract nearly uniform bits from the remaining uncertainty), the parties build a weak form of oblivious transfer in which the sender's other secret is partially hidden, which is then amplified to standard oblivious transfer.

Key unstated prerequisites needed before this node is ready for formalization:

- Single-server private information retrieval and its communication complexity.
- Weak oblivious transfer and its amplification.
- Randomness extraction by universal hashing.

## Depends on

- [Ideal 1-out-of-2, batched and 1-out-of-4 oblivious transfer](oblivious-transfer-functionalities.md)

## Proof depends on

- [Single-server and full-coalition PIR must send the whole database](../../private-information-retrieval/pir-single-server-lower-bound.md)
- [Ideal 1-out-of-2, batched and 1-out-of-4 oblivious transfer](oblivious-transfer-functionalities.md)

## Sources

- G. Di Crescenzo, T. Malkin and R. Ostrovsky, "Single Database Private Information Retrieval Implies Oblivious Transfer", Advances in Cryptology – EUROCRYPT 2000, LNCS 1807, 122–138, [https://doi.org/10.1007/3-540-45539-6_10](https://doi.org/10.1007/3-540-45539-6_10) (main theorem that non-trivial single-database PIR implies oblivious transfer).
