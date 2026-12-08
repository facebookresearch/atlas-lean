# Realizations of an assembly point

`realizations p` is the set `R(p)` of pairs
`(b₁, b₂)` of orientations of `s_i = p.fst` and `s_j = p.snd` (`true` for `→`, `false` for `←`)
that agree with every known orientation of `p`: `b₁` is free when `p.fstOrient = none` and equals
it otherwise, and likewise for `b₂` and `p.sndOrient`. The pair `(b₁, b₂)` stands for the oriented
assembly point obtained from `p` by orienting its unoriented scaffolds.

## Sources

- S. Aganezov, P. Avdeyev, N. Alexeev, Y. Rong and M. A. Alekseyev, "Orienting Ordered Scaffolds: Complexity and Algorithms", arXiv:1911.11190 (2019), Section 2, Eq. (1).
