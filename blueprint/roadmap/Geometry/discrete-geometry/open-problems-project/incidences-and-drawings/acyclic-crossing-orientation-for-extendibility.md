# Acyclic crossing orientation characterizes extendibility

In Chan's $x$-monotone model, with pairwise meetings as proper crossings, form a directed graph on the pseudosegments. At each crossing of $s$ and $t$, put $s\to t$ if $s$ lies below $t$ just to the left of the crossing. The family extends to a pseudoline arrangement in this model if and only if this directed graph is acyclic (Chan, Lemma 3.1).

In an extension, sufficiently far to the left of all crossings, the vertical order respects every edge. Conversely, start with a topological order. Extend an endpoint without crossing as far as possible. When continued extension is blocked by a crossing of two other segments, Chan's endpoint argument lets the extending segment cross one of those two for the first time, in a direction consistent with the same topological order. Each such step adds a new crossing and no pair crosses twice, so the process extends all endpoints while preserving the order invariant.

## Depends on

- [Chan's x-monotone pseudosegment model](chan-x-monotone-pseudosegment-model.md)

## Proof depends on

The finite topological order used above follows by repeatedly removing a source: if no source exists, repeatedly following incoming edges must yield a directed cycle.

## Sources

- Timothy M. Chan, *On Levels in Arrangements of Curves*, Discrete & Computational Geometry 29 (2003), 375–393; [author manuscript](https://tmc.web.engr.illinois.edu/curve.pdf) dated March 20, 2002, §3, Lemma 3.1 and Figure 2(b), pp. 5–6; preliminary version, FOCS 2000, pp. 219–227.
