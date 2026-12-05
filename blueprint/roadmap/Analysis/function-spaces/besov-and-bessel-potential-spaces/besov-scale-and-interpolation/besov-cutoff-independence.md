# The Besov norm is independent of the admissible dyadic cutoff

Two cutoffs satisfying the fixed dyadic construction give the same B_pq^s space and equivalent norms, for every real s and 1≤p,q≤infinity.

## Proof sketch

Apply a new block to the old distribution reconstruction. Frequency support of the two smooth cutoff functions makes only a uniformly finite number of old blocks survive, except for the finitely many low-frequency cases. Uniform L1 kernel bounds control each surviving Lp term. The weights2^(s j) and2^(s k) are comparable for that bounded index difference, and finite sequence convolution is bounded on every ellq endpoint. This gives one norm inequality; reverse the cutoffs for the other.

## Depends on

- [Inhomogeneous Besov spaces B_pq^s](besov-space.md)

## Proof depends on

- [Dyadic blocks reconstruct a tempered distribution](../dyadic-decomposition/dyadic-distribution-reconstruction.md)
- [Uniform Lp bounds for dyadic Bessel multipliers](../dyadic-decomposition/uniform-dyadic-multiplier-bounds.md)

## Sources

- Jöran Bergh and Jörgen Löfström, Interpolation Spaces: An Introduction, Springer-Verlag, 1976 — [source edition](https://www.math.chalmers.se/~bergh/Interpolation.pdf), Definition6.2.2 cutoff independence and the block proof following formula(10), printed pp.141–143.
