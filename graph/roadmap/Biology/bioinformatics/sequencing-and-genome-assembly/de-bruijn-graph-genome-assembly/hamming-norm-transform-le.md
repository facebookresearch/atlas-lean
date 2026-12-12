# The RowDiff anchor optimization never makes a row denser

Let `L` be finite, `succ` a
successor choice, `A : V → L → Bool` an annotation matrix and `a : V → Bool` an anchor vector, and
let `a'` be an anchor vector that keeps every anchor of `a` and also makes an anchor of every
vertex `v` whose transformed row has more set bits than its original row,
`hammingNorm (A v) < hammingNorm (transform succ a A v)`. Here `hammingNorm x`, the Hamming norm
of a row `x : L → Bool`, counts the labels `l` with `x l ≠ 0`, that is, with `x l = true`: the
source's popcount. Then every row of the transform for the new anchors, `transform succ a' A`,
has at most as many set bits as the corresponding row of `A`. (The source's optimization takes
for `a'` exactly the anchors of `a` and those vertices.)

## Sources

- D. Danciu, M. Karasikov, H. Mustafa, A. Kahles and G. Rätsch, *Topology-based sparsification of graph annotations*, Bioinformatics 37 (Supplement 1) (2021) i169–i176, Section 2.3.1, Proposition 4.
