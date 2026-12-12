# The nested-encryption experiment

**The nested-encryption experiment** with challenge bit `b` (Boneh and Shoup, §2.4,
Experiment `b` before Theorem 2.12). Draw the adversary's coins `r`, which fix its challenge
messages `(m₀, m₁)` and the index `d` of the hidden key, then `t` independent keys `ks` from
`Gen` and a ciphertext `c` of `m_b` under the nested cipher `nested S t`; output the adversary's
bit on all keys but the `d`-th (`reveal ks d`) and on `c`. Boneh and Shoup's advantage
`NE(t)adv[A, E] = |Pr[W₀] - Pr[W₁]|` is `advantage (nestedExp S A false) (nestedExp S A true)`.
The experiment does not check that the challenge pair is admissible.

## Sources

- D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6 (2023), §2.4.
