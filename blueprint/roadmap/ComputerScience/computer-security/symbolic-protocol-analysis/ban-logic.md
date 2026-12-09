# BAN analysis with freshness from either input of a secret combination

Construct the many-sorted logic `Logic` on `Formula`, up to `Formula.SynEquiv`, with the
message-meaning rules for shared keys, public keys and secrets, cleartext nonce verification,
jurisdiction, component observation and decryption, and forward freshness rules.
Ciphertexts carry an originator; encrypted message meaning and decryption require that originator
to differ from the observer. Secret combinations are already idealized observations. The supplied
`privateKeyOf` identifies matching private keys. `Logic.hypotheses`, `Logic.postulates` and
`Logic.least` specify derivation from assumptions by these postulates. `Logic.analyses_iff`, with
`IdealizedMessages`, specifies protocol analysis from initial beliefs and idealized observations
to the principals' final beliefs.

## Sources

- M. Burrows, M. Abadi and R. Needham, "A logic of authentication", ACM Transactions on Computer Systems 8(1):18–36 (1990), §§2.1–2.2 and 2.4–2.5, https://doi.org/10.1145/77648.77649. The non-self-origin convention is applied to both encrypted message-meaning rules and all decryption rules; the nonce side condition excludes encryption at every depth. Conjunction rules and ciphertext freshness are also explicit in the authors' SRC Research Report 39, revised February 22, 1990, "Logical postulates", pp. 7–8.
