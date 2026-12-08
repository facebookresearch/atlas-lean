# An adversary in the nested-encryption game

**An adversary in the nested-encryption game** against a `t`-fold nested cipher (Boneh and
Shoup, §2.4, the experiments before Theorem 2.12). With coins `r` drawn from `coins`, it chooses
two challenge messages and the index `d` of the one key it is not given (`choose r`); given all
keys but the `d`-th, as a vector with `none` at `d`, and the challenge ciphertext, it outputs a
bit (`guess r`).

## Sources

- D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6 (2023), §2.4.
