# Functional-encryption semantic-security experiment

For a functionality `F` and
null identifier `ε`, use a perfectly correct `Scheme F`. Sample its master keys and the
adversary's coins, give the adversary the master public key and a freshly generated `sk_ε`,
and answer adaptive key queries in both stages with fresh key-generation randomness.
Encrypt exactly one message of the first stage's challenge pair, selected by `b`.
Output the adversary's bit only if `F` agrees on the pair for `ε` and every identifier
queried in either stage; otherwise output `0` (`false`). The subtype specifies the exact
distribution for each challenge bit, including the abort outcome.

The null key is generated: the adversary receives `S.keygen kp.2 ε`, whatever it contains. This
differs from Boneh, Sahai and Waters, §2 ("The empty key"), where the key for the empty
identifier is itself empty, so evaluating the public leakage function needs no master-secret
data. Returning `false` on challenge pairs or queries that are not admissible is this
definition's extension of their §4 game, which restricts the adversary to admissible ones.

## Sources

- D. Boneh, A. Sahai and B. Waters, *Functional Encryption: Definitions and Challenges*, TCC 2011, LNCS 6597; D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6, 2023. This states the concrete adaptive indistinguishability experiment.
