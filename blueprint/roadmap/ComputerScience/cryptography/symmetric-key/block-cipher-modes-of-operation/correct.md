# Correctness of nonce-based encryption

**Correctness of nonce-based encryption** (Boneh and Shoup, §5.5, p. 202). For every key in
the support of `gen`, every message and every nonce, decrypting the honest ciphertext with the
same nonce recovers the message. This is ordinary symmetric encryption correctness when the nonce
is carried in the input and in the ciphertext and encryption is a point mass.
