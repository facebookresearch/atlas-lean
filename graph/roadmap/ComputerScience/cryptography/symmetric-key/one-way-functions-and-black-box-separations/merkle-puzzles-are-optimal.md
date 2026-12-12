# Merkle puzzles are optimal for key agreement in the random oracle model

Barak and Mahmoody proved that any key-agreement protocol built only from a random oracle can be broken with quadratically many oracle queries, so Merkle's puzzles achieve the best possible gap between honest parties and eavesdroppers.

**Theorem (Barak–Mahmoody, 2009).** Let $\Pi$ be a two-party key-agreement protocol in the random oracle model in which Alice and Bob each make at most $n$ queries to a uniformly random function $H : \{0,1\}^* \to \{0,1\}$ (or to $\{0,1\}^m$), and at the end output keys that agree with probability at least $\rho$. For every $\delta > 0$ there is an eavesdropper Eve who sees the transcript, makes $O(n^2/\delta^2)$ queries to $H$, and outputs a key equal to Bob's with probability at least $\rho - \delta$. Merkle's puzzles show this is tight: with $n$ honest queries, any eavesdropper needs $\Omega(n^2)$ queries.

## Expansion

Eve repeatedly samples, conditioned on the transcript and on all oracle answers she has learned, a full view of Alice consistent with them, and queries $H$ on every point in the sampled view that is not yet known; she also learns the intersection of Alice's and Bob's queries. A potential argument shows that after $O(n^2/\delta^2)$ queries the probability that Bob's view contains an unlearned query also asked by Alice is below $\delta$, after which Eve's sampled view of Alice is distributed as Alice's true view given Bob's, and outputting Alice's sampled key agrees with Bob's key with probability at least $\rho - \delta$.

Key unstated prerequisites needed before this node is ready for formalization:

- The random oracle model and query complexity of oracle algorithms.
- Key-agreement protocols and their correctness and secrecy.
- The Impagliazzo–Rudich attack and conditional sampling of views.

## Depends on

- [The random oracle model](../../public-key/random-oracle-constructions/the-random-oracle-model.md)

## Proof depends on

- [No relativizing construction of key agreement from one-way permutations](../../public-key/hardness-assumptions/no-relativizing-construction-of-key-agreement.md)
- [The random oracle model](../../public-key/random-oracle-constructions/the-random-oracle-model.md)

## Sources

- B. Barak and M. Mahmoody-Ghidary, "Merkle puzzles are optimal — an $O(n^2)$-query attack on any key exchange from a random oracle", Advances in Cryptology – CRYPTO 2009, LNCS 5677, 374–390, [https://doi.org/10.1007/978-3-642-03356-8_22](https://doi.org/10.1007/978-3-642-03356-8_22) (main theorem (the O(n^2)-query attack)).
