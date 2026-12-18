# Assembly point between two scaffolds

An assembly point `(s_i, s_j)` is an adjacency
between the scaffolds `fst = s_i` and `snd = s_j`, written with `s_i < s_j`. The field
`fstOrient` is `some true` when `s_i` is known to be in its original orientation (written
`→s_i`), `some false` when it is known to be reverse-complemented (`←s_i`), and `none` when its
orientation is unknown; `sndOrient` records the orientation of `s_j` in the same way. The point
is oriented when both fields are `some`, semi-oriented when exactly one is, and unoriented when
neither is.

## Sources

- S. Aganezov, P. Avdeyev, N. Alexeev, Y. Rong and M. A. Alekseyev, "Orienting Ordered Scaffolds: Complexity and Algorithms", arXiv:1911.11190 (2019), Section 2.
