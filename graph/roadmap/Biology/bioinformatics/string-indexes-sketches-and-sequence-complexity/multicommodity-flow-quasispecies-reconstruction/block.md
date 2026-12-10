# Block of an overlap word

The vertices `x` of the read graph with `InBlock i w x`: the
reads of `A i` whose suffix of length `overlapLength A i` is `w` and the reads of `A (i + 1)`
whose prefix of that length is `w`.

## Sources

- Skums et al. (2013), doi:10.1186/1471-2105-14-S9-S2, Methods, "AmpMCF algorithm", Lemma 1 (the bipartite clique of a consistent overlap).
