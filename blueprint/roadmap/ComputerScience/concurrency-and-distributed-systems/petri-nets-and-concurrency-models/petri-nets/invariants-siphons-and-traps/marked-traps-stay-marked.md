# Marked traps stay marked

Let $N$ be an ordinary [Petri net](../part-01/place-transition-petri-nets.md), let $Q$ be a [trap](../part-02/siphons-and-traps.md) of $N$ and let $M [\sigma\rangle M'$. If $M$ puts a token on some place of $Q$, then so does $M'$. Consequently, if $M$ is reachable from $M_0$ and $M_0$ marks a trap, $M$ marks it.

## Depends on

- [Siphons and traps](../part-02/siphons-and-traps.md)
- [Reachability set and reachability graph](../part-01/reachability-set-and-reachability-graph.md)

## Sources

- J. Esparza, *Petri Nets*, lecture notes, Technical University of Munich, version of 18 June 2019, <https://archive.model.in.tum.de/um/courses/petri/SS2019/PNSkript.pdf>, Proposition 4.4.8 ("Fundamental property of traps") with its proof and Corollary 4.4.9, pp. 92–93.
