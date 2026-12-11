# Nonce-based symmetric encryption

**Nonce-based symmetric encryption** (Boneh and Shoup, §5.5, pp. 201–202). A scheme on
messages `M`, keys `K`, nonces `N` and ciphertexts `C` has a key distribution `gen`, deterministic
encryption `enc k m n`, and deterministic decryption `dec k c n`, with `none` denoting failure.
The nonce is an external input to both algorithms. Correctness is a separate predicate.
