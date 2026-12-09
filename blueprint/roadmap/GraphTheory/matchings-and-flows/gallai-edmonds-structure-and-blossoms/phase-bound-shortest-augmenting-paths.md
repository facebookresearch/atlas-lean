# Hopcroft–Karp phase bound in finite general graphs

A run starting with the empty
matching and taking inclusion-maximal families of vertex-disjoint shortest augmenting paths
strictly increases shortest augmenting length after each active phase. With `s = N.card` the
matching number and `n = Fintype.card V`, it reaches a maximum matching within
`⌈√s⌉ + ⌊√s⌋` augmentation phases, bounded by `2√s + 1 ≤ √(2n) + 1`. In bipartite graphs it
reaches a maximum matching within `2√n` phases. Length counts edges. Runs are extended by
stationary steps after termination; strict increase compares only existing augmenting paths.
In particular, graphs of matching number zero require zero augmentation phases.

## Sources

- J. E. Hopcroft and R. M. Karp, *An n^{5/2} algorithm for maximum matchings in bipartite graphs*, SIAM Journal on Computing 2 (1973), §2; N. Blum, *Maximum Matching in General Graphs Without Explicit Consideration of Blossoms Revisited*, https://arxiv.org/abs/1509.04927, §3; U. Zwick, *Lecture notes on: Maximum matching in bipartite and non-bipartite graphs*, §5; S. Micali and V. V. Vazirani, *An O(sqrt(|V|) |E|) algorithm for finding maximum matching in general graphs*, FOCS (1980).
