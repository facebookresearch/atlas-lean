# Is Support Irreducible

A matrix is support-irreducible if each index can reach every other index by following
nonzero off-diagonal entries from row to column. Reachability includes paths of length zero,
so this holds for all one-index matrices (including zero), and vacuously on an empty index type.
Unlike Mathlib's `Matrix.IsIrreducible`, this does not require nonnegative entries or positive
path lengths.
