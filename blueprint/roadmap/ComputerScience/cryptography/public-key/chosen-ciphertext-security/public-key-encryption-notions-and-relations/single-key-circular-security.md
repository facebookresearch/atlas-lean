# Single-key circular security

Specify a security predicate by negligible distinguishing
advantage between `(pk, E(pk, sk))` and `(pk, E(pk, 0^{|sk|}))` for every admissible adversary
family. The key pair comes from one key-generation draw, and each encryption uses the scheme's
probability distribution. The distinguishing normalization is the absolute difference of the
two acceptance probabilities (`advantage`).

This is the fixed-length instance: at parameter `n`, messages are `Fin (length n) → Bool`, and
`encode n` injectively represents secret keys in that space. Thus the zero message has precisely
the encoded secret key's length, and ordinary CPA challenge messages also have equal length.

With `CPAClass = some ⟨Admissible, h⟩`, additionally require CPA security for that class when the
adversary receives one encryption of the paired secret key before choosing its ordinary challenge
messages. This refinement uses `pubCpaGame` and its guessing normalization `|Pr[win] - 1/2|`;
`CPAClass = none` specifies only the ciphertext distinguishing definition.

`CircularAdmissible` and the optional CPA class must supply the intended efficient adversary
families (including their coin sampling) relative to the chosen efficient encoding and scheme
algorithms.
The framework does not yet formalize probabilistic polynomial time; neither unrestricted
adversaries nor a polynomial query bound is substituted for it. Nonempty coin types and inhabited
admissible classes exclude vacuous security. Semantic security alone does not imply circular
security in general; that observation is context for this definition, not a construction here.

## Sources

- D. Boneh, S. Halevi, M. Hamburg and R. Ostrovsky, *Circular-Secure Encryption from Decision Diffie-Hellman*, CRYPTO 2008, LNCS 5157; D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6, 2023.
