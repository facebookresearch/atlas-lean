# Fixed-key CPA test

For a given public key, the test runs the bit-guessing game that samples
`A`'s coins, encrypts the selected message under that same key, and passes the ciphertext to `A`.
There is no key-generation sample in the resulting game.
