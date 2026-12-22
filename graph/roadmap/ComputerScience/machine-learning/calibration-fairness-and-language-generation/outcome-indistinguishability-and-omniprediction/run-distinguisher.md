# Run Distinguisher

Run a distinguisher on a batch `z`, given the predictor `p` and a `k`-bit description
`code`: it sees `z` alone (no access), `z` and the predictions of `p` at `z`'s individuals
(sample access), `z` with its oracle queries answered by `p` (oracle access), or `z` and `code`
(code access). The result is the law of its output bit, its own randomness included.
