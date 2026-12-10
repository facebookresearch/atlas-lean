# The adversary that decrypts under the public key

For a DEM `D` with keys in `K`, the
public-key adversary with public keys in `K` and ciphertexts in `Unit × C` that draws its coins
from `μ`, challenges with the messages `(m₀, m₁)` and, on the public key `pk` and a ciphertext
`(e, c)`, guesses `1` exactly when `D` decrypts `c` under the key `pk` to `m₁`.

## Sources

- D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6, Attack Game 11.1 (p. 436), the semantic-security game of public-key encryption, whose adversary receives the public key, and Exercise 11.9 (p. 461), the hybrid scheme it attacks; the book does not give this adversary.
