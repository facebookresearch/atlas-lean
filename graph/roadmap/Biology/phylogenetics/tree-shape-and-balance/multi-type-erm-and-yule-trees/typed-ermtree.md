# Two-type ERM tree from noise

The tree with `n` leaves of the two-type equal-rates-Markov
model with propagation probabilities `q`, started from a single leaf of type `i₀` and built from a
sequence `W` of noise points in the square `[0, 1] × [0, 1]`; the propagation probability
`q i s` is the probability that a leaf of type `i` receives two new leaves whose types form the
unordered pair `s`. For `n ≥ 1`, write `(u, v)` for the noise point `W n`. The tree with `n + 1`
leaves is obtained from the tree with `n` leaves by turning its leaf at position
`min ⌊u n⌋ (n - 1)`, counting from the left from `0`, into a branch point of the leaf's type `i`
with two new leaves: both of type `0` if `v` is less than the probability that a leaf of type `i`
receives two leaves of type `0`; one of each type, the leaf of type `0` on the left, if `v` is at
least that probability but less than its sum with the probability of one leaf of each type; and
both of type `1` otherwise. For `n = 0` the tree is the initial leaf.

## Sources

- L. Popovic and M. Rivas, *Topology and inference for Yule trees with multiple states*, Journal of Mathematical Biology 73 (2016), 1251–1291, https://doi.org/10.1007/s00285-016-0992-6; numbering of arXiv:1409.2957 (2014), *Topology and inference for multi-type Yule trees* (the version read), Section 2, p. 4.
