# Fixation bound from the average out-degree for the death-Birth Moran process

**Fixation bound from the average out-degree for the death-Birth Moran process** (Tkadlec,
Pavlogiannis, Chatterjee and Nowak 2020, Lemma 1). Let `W` be the weight matrix of a population
structure on a finite vertex set `V` of size `N`: the weight `w_uv = W u v` of the edge from `u` to
`v` is nonnegative, there are no self-loops (`w_vv = 0`), and the structure is strongly connected
in the sense of `Matrix.IsIrreducible`: every ordered pair of vertices, a vertex and itself
included, is joined by a directed path of positive length along edges of positive weight. Edges
may be directed, and weights need not be symmetric. Let `d = (1/N) ∑_u #{v | w_uv > 0}` be the
average out-degree (`averageOutDegree`), and `ρ_dB` the probability that a single mutant of
fitness `r`, placed at a uniformly random vertex, reaches fixation under death-Birth updating
(`fixationProb`, `transitionMatrix`). Then for every `r > 1`:

* `ρ_dB ≤ d r / (d r + d + r - 1)`;
* this bound tends to `d / (d + 1)` as `r → ∞`;
* `ρ_dB ≤ d / (d + 1) < 1`, a bound uniform in `r`.

Without self-loops, strong connectivity in this sense excludes a single vertex: the vertex set is
empty or has at least two vertices.

## Sources

- J. Tkadlec, A. Pavlogiannis, K. Chatterjee and M. A. Nowak, "Limits on amplifiers of natural selection under death-Birth updating", PLoS Comput. Biol. 16 (2020) e1007494, Lemma 1; proof in S1 Appendix.
