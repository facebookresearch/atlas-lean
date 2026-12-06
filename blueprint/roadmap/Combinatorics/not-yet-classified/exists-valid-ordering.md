# Valid Ordering

For every positive real `c`, there is a threshold such that for every prime `p` at or
above that threshold, a finite subset of `ZMod p` avoiding zero and of size at most
`exp (c * (log p) ^ (1 / 4))` has an ordering with pairwise distinct nonempty partial sums.

The empty prefix is omitted, so the total sum may be zero.

This is Theorem 1.2 of Benjamin Bedert and Noah Kravitz, *Graham's rearrangement conjecture
beyond the rectification barrier* (arXiv:2409.07403v2), using the existing formalization
of their prime-field theorem.
