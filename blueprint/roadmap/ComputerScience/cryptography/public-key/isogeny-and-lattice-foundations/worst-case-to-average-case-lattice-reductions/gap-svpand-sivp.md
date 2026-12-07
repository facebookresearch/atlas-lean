# Approximate lattice problems GapSVP and SIVP

For a dimension-dependent factor
`γ` with `γ n ≥ 1`, specify the two problems on the full-rank Euclidean lattice
`L = Submodule.span ℤ (Set.range b)` given by a real basis `b`.

GapSVP's yes inputs satisfy `ZLattice.firstMinimum L ≤ d`; its no inputs satisfy
`γ n * d < ZLattice.firstMinimum L`. Its promise is `gapSVPPromise`, the union of these
sets, so the intermediate region is outside the promise. The threshold `d` ranges over
`ℝ`. Regev, Definition 2.6, and Peikert, Definition 2.4, take `d > 0`; the sets here also
classify nonpositive thresholds, which are not inputs of either source problem.

SIVP's acceptable outputs are exactly the families of `n` lattice vectors linearly
independent over `ℝ`, each of norm at most `γ n * ZLattice.lastMinimum L`.
They need not be integer bases of `L`. Positive dimension is required for the page's
shortest nonzero-vector description: the imported minima use infima, and in dimension
zero the first minimum is zero with no nonzero vector attaining it.

## Sources

- O. Regev, *On Lattices, Learning with Errors, Random Linear Codes, and Cryptography*, JACM 56 (2009), article 34; STOC (2005). C. Peikert, *Public-Key Cryptosystems from the Worst-Case Shortest Vector Problem*, STOC (2009).
