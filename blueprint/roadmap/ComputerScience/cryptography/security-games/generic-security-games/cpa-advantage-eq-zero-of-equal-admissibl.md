# Zero one-time advantage from equal admissible ciphertext laws

If the adversary makes
zero encryption queries across both stages and only selects `Admissible` challenge pairs at
supported coin values, equality of the ciphertext laws for every `Admissible` pair suffices for
zero guessing advantage. The ciphertext laws average over key generation and encryption
randomness, and no equality is required for inadmissible pairs. Key generation, encryption,
and adversary randomness may be arbitrary, possibly nonuniform, probability mass functions.
The carrier types need not be finite. This generalizes the equal-length restriction of Boneh
and Shoup's one-time semantic-security game (§2.2.2, Attack Game 2.1).
