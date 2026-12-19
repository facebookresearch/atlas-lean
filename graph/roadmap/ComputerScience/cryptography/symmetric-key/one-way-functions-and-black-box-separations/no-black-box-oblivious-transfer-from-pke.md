# No black-box construction of oblivious transfer from public-key encryption

Gertner, Kannan, Malkin, Reingold and Viswanathan showed that public-key encryption does not imply oblivious transfer in a black-box way, while public-key encryption whose public keys can be sampled obliviously does imply it.

**Theorem (Gertner–Kannan–Malkin–Reingold–Viswanathan, 2000).** (a) Let $(\mathrm{Gen}, \mathrm{Enc}, \mathrm{Dec})$ be a public-key bit-encryption scheme with an oblivious key sampler $\mathrm{OGen}$ such that: the public keys output by $\mathrm{OGen}$ are computationally indistinguishable from those output by $\mathrm{Gen}$; and semantic security holds for keys produced by $\mathrm{OGen}$ even against an adversary that is given the random coins used by $\mathrm{OGen}$. Then there is a two-message one-out-of-two oblivious transfer protocol secure against semi-honest sender and receiver: the receiver with choice $c$ generates $pk_c$ with $\mathrm{Gen}$ and $pk_{1-c}$ with $\mathrm{OGen}$, the sender returns $\mathrm{Enc}_{pk_0}(b_0)$ and $\mathrm{Enc}_{pk_1}(b_1)$, and the receiver decrypts the $c$-th ciphertext. (b) There is no black-box construction of semi-honest one-out-of-two oblivious transfer from semantically secure public-key encryption: for every candidate construction there is an oracle relative to which public-key encryption exists, against adversaries making polynomially many oracle queries, but the construction's oblivious transfer protocol is insecure.

## Expansion

Part (a): the sender's view consists of two public keys, one honestly generated and one obliviously sampled, which are indistinguishable, so it hides $c$; the receiver's view includes the coins of $\mathrm{OGen}$, and semantic security given these coins hides $b_{1-c}$. Retaining the sampling coins is exactly what the semi-honest receiver does, so security must hold given them. Part (b) uses an oracle that implements public-key encryption through a random trapdoor function in which key generation reveals the secret key to whoever samples the public key, so that every party who can produce a public key can also decrypt under it; relative to this oracle, an oblivious transfer protocol yields, via an analysis of the oracle queries in a two-party protocol, a semi-honest party that learns the other party's private input, while public-key encryption remains secure against outsiders.

Key unstated prerequisites needed before this node is ready for formalization:

- Semi-honest security of oblivious transfer, including the receiver's retained random coins.
- Oblivious key sampling and semantic security conditioned on the sampler's coins.
- Black-box separations through oracles and the analysis of oracle queries in two-party protocols.

## Depends on

- [Black-box constructions and oracle separations](../../public-key/hardness-assumptions/black-box-constructions-and-oracle-separations.md)
- [Ideal 1-out-of-2, batched and 1-out-of-4 oblivious transfer](../../signatures-and-protocols/secure-multiparty-computation/oblivious-transfer-protocols/oblivious-transfer-functionalities.md)

## Proof depends on

- [Black-box constructions and oracle separations](../../public-key/hardness-assumptions/black-box-constructions-and-oracle-separations.md)

## Sources

- Y. Gertner, S. Kannan, T. Malkin, O. Reingold and M. Viswanathan, "The relationship between public key encryption and oblivious transfer", Proc. 41st IEEE FOCS (2000), 325–335, [https://doi.org/10.1109/sfcs.2000.892121](https://doi.org/10.1109/sfcs.2000.892121) (the construction of oblivious transfer from encryption with oblivious key generation, and the black-box separation of oblivious transfer from public-key encryption).
