# Outward-first orientation of a smooth boundary

An oriented smooth real manifold of
positive dimension has a unique smooth boundary orientation: the sign of an ordered boundary
basis is the ambient sign after prepending any outward transverse vector. Outward means
`dt(v) < 0` in every inward half-space chart, so neither the chart nor the outward vector is
chosen in the prescription. No Riemannian metric is required.

The dimension is written `k + 1`. When `k = 0`, the boundary basis is empty and `Fin.cons`
contains only the outward vector; `basisSign` still distinguishes the two signs of the point.
The manifold uses the standard Hausdorff and second-countable convention.
The smooth boundary structure is supplied explicitly, with smooth inclusion whose differential
identifies its tangent space with `ker dt`. This is the usual meaning of smooth boundary,
expressed explicitly because the boundary set alone does not supply a manifold structure.

## Sources

- R. Sjamaar, *Manifolds and Differential Forms*, revised 2017, §9.1 and Example 9.6; L. Sadun, *Notes on Differential Forms*, chapter 2, §1, p. 13 (arXiv:1604.07862v1); Tau Ceti differential-geometry roadmap, §5.1, outward-first convention.
