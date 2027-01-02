# Special honest-verifier zero-knowledge Sigma protocols are witness independent

Let $\Pi$ be a [Sigma protocol](../../zero-knowledge-proofs/sigma-protocol.md) for a binary relation $R \subseteq Y \times X$ that is [perfect special honest-verifier zero knowledge](../../zero-knowledge-proofs/special-hvzk.md) with per-challenge simulator $\mathrm{Sim}$. Then $\Pi$ is **perfectly witness independent** (witness indistinguishable against arbitrary, possibly malicious, verifiers): for every statement $y \in Y$, every pair of witnesses $x_0, x_1 \in X$ with $(y, x_0) \in R$ and $(y, x_1) \in R$, and every (deterministic or randomized) verifier strategy $V^*$ that selects a challenge $c = V^*(y, t, r_V)$ after seeing the prover's first message $t$, the distribution of the verifier's view $(r_V, t, c, z)$ when interacting with the honest prover $P(y, x_0)$ is identical to its distribution when interacting with $P(y, x_1)$.

In particular, the [OR composition of two special honest-verifier zero-knowledge Sigma protocols](or-composition-of-sigma-protocols.md) is perfectly witness independent: when both statements $y_0$ and $y_1$ have witnesses, no verifier can distinguish a prover using a witness for $y_0$ from a prover using a witness for $y_1$.

## Depends on

- [A Sigma protocol](../../zero-knowledge-proofs/sigma-protocol.md)
- [Perfect special honest-verifier zero knowledge](../../zero-knowledge-proofs/special-hvzk.md)
- [OR composition of Sigma protocols](or-composition-of-sigma-protocols.md)

## Proof depends on

None.

## Expansion

A good expansion checks the statement against §19.8.2 and Theorem 19.20 of the first source cited below, which is about an adversary that interacts with several instances of the prover, and gives a page to that form.

## Sources

The main result is derived here. The following sources are credited for the notion of witness independence only.

- D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.4, September 2017, <https://crypto.stanford.edu/~dabo/cryptobook/BonehShoup_0_4.pdf>, §19.8.2, Theorem 19.20 (not read; unverified).
- R. Cramer, I. Damgård, and B. Schoenmakers, "Proofs of partial knowledge and simplified design of witness hiding protocols", *CRYPTO 1994*, LNCS 839, Springer, 1994, Proposition 1 of the report version, CWI report CS-R9413 (not read; unverified).
