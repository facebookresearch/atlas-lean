# The hybrid reduction of a multi-challenge CPA adversary

For a multi-challenge
left-or-right CPA adversary `B` and a number `t ≥ 1`, the single-challenge CPA adversary
(`CPAAdversary`) whose coins are the coins `r` of `B` together with an index `i` drawn uniformly
from `0, …, t - 1`. Its first stage runs `B` on `r`, answers the queries `(m₀, m₁)` of `B`
numbered `0, …, i - 1` by encryption-oracle queries on `m₁`, and at the query of `B` number `i`
stops and outputs that pair as its challenge. Its second stage continues `B` with the challenge
ciphertext as the answer to that query, answers every later query `(m₀, m₁)` of `B` by an oracle
query on `m₀`, and outputs the bit of `B`. If `B` stops after at most `i` queries, the challenge
pair is `(default, default)` and the second stage outputs the bit of `B` without querying. This is
the adversary of Boneh and Shoup's proof of Theorem 5.1, which answers the queries of `B` other
than number `i` with fresh keys of its own, with the encryption oracle in place of those keys.

## Sources

- D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6, 2023, Section 5.2, proof of Theorem 5.1.
