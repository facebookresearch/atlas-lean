# Face distributions are full-support probability distributions

Let `K` be pure of
dimension `d` (`IsPure`) with a full-support probability distribution `probTop` on its `d`-faces
(`IsWeighting K (d+1)`). Then for every `k ≤ d + 1` (that is, `-1 ≤ i ≤ d` with `k = i + 1`),
the downward-rule distribution `faceDistribution K d k probTop` is a full-support probability
distribution on the faces with `k` vertices. Purity and the top full support force every lower
face set to be nonempty, so no extra nonemptiness hypothesis is needed.

At the `k = 0` endpoint (`i = -1`), `facesOfCard K 0 = {∅}` because `IsSimplicialComplex` is
downward-closed and `IsWeighting K (d+1)` forces `K` nonempty; the downward rule then gives the
empty face mass one (`Π_{-1}(∅) = 1` in the page's dimension notation). With
`probTop := uniformWeighting K d` (a weighting by `uniformWeighting_isWeighting` when the `d`-faces
are nonempty), this is the page's default uniform `Π_d`.

## Sources

- I. Oppenheim, "Local spectral expansion approach to high dimensional expanders Part I: Descent of spectral gaps", Discrete & Computational Geometry 59 (2018) 293-330, arXiv:1709.04431; I. Dinur, T. Kaufman, "High dimensional expanders imply agreement expanders", FOCS (2017), ECCC TR17-089; A. Lubotzky, "High dimensional expanders", Proceedings of the ICM (2018), arXiv:1712.02526.
