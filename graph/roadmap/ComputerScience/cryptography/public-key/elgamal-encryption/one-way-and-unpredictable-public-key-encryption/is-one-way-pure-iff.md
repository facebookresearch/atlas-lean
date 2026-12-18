# One-wayness with deterministic keys and encryption

With finite nonempty message spaces
and decidable message equality, when `kp n` is the fixed key pair and `enc n` is a deterministic
encryption function, the family is one-way exactly when the average, over messages, of the
adversary's probability of guessing `some m` on input `(pk, enc n pk m)` is negligible for every
admissible adversary.
