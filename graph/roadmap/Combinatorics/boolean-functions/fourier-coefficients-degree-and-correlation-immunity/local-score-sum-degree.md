# Bounded Fourier degree is equivalent to a sum of local tests

A real score on $n$ bits has degree at most $k$ precisely when it is a finite sum of local
scores, each determined by at most $k$ input positions. The local sets may overlap,
and scalar weights can be incorporated into the scores. No nonzero assumption is needed.

## Sources

- R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1), May 2021 arXiv edition, Exercise 1.10(b), p. 36, which asks for the equivalence between bounded real degree and linear combinations of functions on at most k coordinates. This certificate absorbs the scalars into the local scores and also covers the zero score, k=0 and dimensions below k.
