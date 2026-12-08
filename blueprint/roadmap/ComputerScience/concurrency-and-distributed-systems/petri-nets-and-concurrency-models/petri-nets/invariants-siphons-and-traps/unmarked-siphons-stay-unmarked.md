# Unmarked siphons stay unmarked

Let $N$ be an ordinary [Petri net](../part-01/place-transition-petri-nets.md), let $S$ be a [siphon](../part-02/siphons-and-traps.md) of $N$ and let $M [\sigma\rangle M'$. If $M$ puts no token on any place of $S$, then neither does $M'$. Consequently, if $M$ is reachable from $M_0$ and $M_0$ leaves a siphon unmarked, $M$ leaves it unmarked.

## Depends on

- [Siphons and traps](../part-02/siphons-and-traps.md)
- [Reachability set and reachability graph](../part-01/reachability-set-and-reachability-graph.md)

## Sources

- J. Esparza, *Petri Nets*, lecture notes, Technical University of Munich, version of 18 June 2019, <https://archive.model.in.tum.de/um/courses/petri/SS2019/PNSkript.pdf>, Proposition 4.4.2 ("Fundamental property of siphons") with its proof and Corollary 4.4.3, p. 91.
