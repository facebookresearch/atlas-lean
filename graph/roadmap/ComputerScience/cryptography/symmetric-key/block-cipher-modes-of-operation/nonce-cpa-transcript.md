# Nonce CPA experiment with its nonce transcript

**Nonce CPA experiment with its nonce transcript** (Boneh and Shoup, Attack Game 5.3).
Sample a key and independent adversary coins once. With `b` fixed for the entire run, reply to
every query with the encryption of the selected message (`false` for left, `true` for right)
under the supplied nonce. Return the guess and the list of nonces in query order. This evaluator
also runs adversaries that repeat a nonce, without aborting; `NonceRespecting` restricts which
adversaries count for security.
