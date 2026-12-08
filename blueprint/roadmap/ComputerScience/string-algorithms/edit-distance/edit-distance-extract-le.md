# Shifted windows are close in edit distance

For a list `x` over a type whose Boolean
equality test agrees with equality and natural numbers `i`, `j`, `m`, the windows
`x.extract i (i + m)` and `x.extract j (j + m)` of length at most `m` starting at `i` and at `j` are
at distance at most `2 * Nat.dist i j`: delete the first `|i - j|` elements of one and append the
next `|i - j|` elements of `x`.

## Sources

- S. Ganguly, E. Mossel and M. Z. Rácz, "Sequence assembly from corrupted shotgun reads", arXiv:1601.07086 (2016), Appendix A, proof of Lemma 4.3 (`ed (X [1, m], X [1 + k, m + k]) ≤ 2k`), and Corollary 4.4(a).
