# Etcr Game

The enhanced target-collision game: a key `k ← H.gen` and coins `r` are drawn independently,
the adversary commits to `commit r`, and it wins when `find k r` returns a pair that is an
enhanced collision with `(k, commit r)`; returning no pair loses.
