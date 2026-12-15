# The birthday collision finder

Let `f : M → D` with `M, D` finite. Sampling `s`
independent uniform messages and searching their digests for a collision with distinct messages
makes `s` evaluations of `f`, never outputs a non-collision, and succeeds with probability at
least `1 - e ^ (-s * (s - 1) / (2 * |D|)) - C(s, 2) / |M|`. When `|M| ≥ 100 * |D|` and
`s = Nat.ceil (2 * Real.sqrt |D|) + 1`, the success probability is at least `1 / 2`. The bound
holds for every `f`, not only for regular functions.

`M` and `D` are required to be nonempty finite types with decidable equality: the source's
finite message and digest sets, where nonemptiness carries the uniform distributions and
decidable equality is needed by the search.

## Sources

- D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6, 2023, Lemma 8.2 (whose proof uses the birthday bound, Corollary B.2).
