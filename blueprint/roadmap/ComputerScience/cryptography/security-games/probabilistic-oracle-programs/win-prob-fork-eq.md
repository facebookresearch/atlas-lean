# The fork succeeds at position `p`, in rewinding form

The probability that the forking
algorithm succeeds with position `p` is the probability that `replayBit A p x v` and
`replayBit A p x v'` both hold and `v ≠ v'`, for `x` drawn from `replayInput X` and independent
uniform answers `v` and `v'`. With `winProb_namesFreshAt_eq`, these are the two sides of the
rewinding lemma for the distribution `replayInput X` and the tests `replayBit A p`.
