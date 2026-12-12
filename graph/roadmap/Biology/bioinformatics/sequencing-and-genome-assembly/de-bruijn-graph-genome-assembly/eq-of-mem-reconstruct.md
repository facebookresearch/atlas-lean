# RowDiff reconstruction returns the original row whenever it halts

For a successor choice
`succ : V → Option V`, an anchor vector `a : V → Bool` and an annotation matrix given by its rows
`A : V → L → Bool`, if Algorithm 1, run on the transformed matrix `transform succ a A` from a
vertex `i`, halts and returns the row `r`, then `r = A i`.

## Sources

- D. Danciu, M. Karasikov, H. Mustafa, A. Kahles and G. Rätsch, *Topology-based sparsification of graph annotations*, Bioinformatics 37 (Supplement 1) (2021) i169–i176, Section 2.2, Proposition 2.
