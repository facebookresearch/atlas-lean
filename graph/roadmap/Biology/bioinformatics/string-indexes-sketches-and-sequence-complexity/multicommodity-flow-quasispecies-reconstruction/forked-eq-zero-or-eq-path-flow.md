# Unsplittable commodities on the forked read graph

Every flow `g i` of a feasible solution
of the covering program on `forkedGraph A m`, from `base source` to `base sink` with the demands
`forkedDemand A m`, is either `0` or the flow `pathFlow (forkedGraph A m) P c` of a path `P` from
`base source` to `base sink` with a value `0 < c ≤ 1`.

## Sources

- Skums et al. (2013), doi:10.1186/1471-2105-14-S9-S2, Methods, "AmpMCF algorithm", Equations (2)–(8) (the constraints (4) guarantee that the flows `g^i` are unsplittable).
