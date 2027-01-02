# Single-challenge, non-adaptive and multi-challenge chosen-ciphertext security of public-key encryption

For a family of public-key schemes `Sch n` on bitstrings, the
predicate: every efficient adversary has negligible advantage `|Pr[b̂ = b] - 1/2|` in the
bit-guessing game, where a uniform bit `b` is drawn and the experiment `pubCCAVariantExp` with
bit `b` is run.

In the experiment the adversary receives the public key and queries a challenger.
- A challenge query is a pair `(m₀, m₁)` of messages of the same length; the challenger returns
  an encryption of `m_b` under the public key.
- A decryption query is a ciphertext; the challenger returns its decryption under the secret
  key, or `⊥` when it is a ciphertext already returned for a challenge query. So a challenge
  ciphertext is never decrypted once it has been returned.
- At the end the adversary outputs a guess `b̂` for the bit.

The variant `v` restricts the queries.
- `single` (1CCA): at most one challenge query, with decryption queries before and after it.
- `nonAdaptive`: at most one challenge query, with every decryption query before it.
- `multiChallenge`: polynomially many challenge queries under the common bit `b`,
  with decryption queries before, between and after them.

For `single` and `nonAdaptive` the interaction may end before any challenge query is made.

An efficient adversary is a polynomial `budget` and two polynomial-time functions of the view
(`IsPolyTime`), `next` choosing the next query and `guess` the final bit. At parameter `n` it has
`budget n` uniform random bits and makes at most `budget n` queries, each of length at most
`budget n`. A query outside its variant's rules, or a challenge pair of unequal lengths, ends the
interaction, after which the adversary can only guess. Correctness and efficiency of the scheme
itself are separate properties.

## Sources

- [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography* (version 0.6, January 2023: Section 12.1, Attack Game 12.1 and Definition 12.1, pp. 467–468, for the multi-challenge notion and Definition 12.2, p. 468, for 1CCA, in the bit-guessing version of (12.1) and (12.2), p. 469, whose advantage is half that of those definitions; and Section 12.11, Exercise 12.28, p. 522, for the non-adaptive notion)](<https://crypto.stanford.edu/~dabo/cryptobook/BonehShoup_0_6.pdf>). There the adversary may not submit a challenge ciphertext for decryption; here such a query is answered with `⊥`.
- For 1CCA: [J. Katz and Y. Lindell, *Introduction to Modern Cryptography* (third edition, CRC Press, 2020, Chapter 12, chosen-ciphertext security of public-key encryption)](<https://doi.org/10.1201/9781351133036>) (not read; unverified).
