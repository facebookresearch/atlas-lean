# RowDiff reconstruction halts everywhere iff sinks and RowDiff cycles hold anchors

Let the
vertex type `V` be finite, `succ : V → Option V` a successor choice and `a : V → Bool` an anchor
vector. For any matrix `B : V → L → Bool` it runs on, such as the transformed matrix, Algorithm 1
halts from every starting vertex (`reconstruct succ a B i` is defined for every `i`) if and only
if every sink, a vertex `u` with `succ u = none`, is an anchor and every RowDiff cycle contains at
least one anchor.

## Sources

- D. Danciu, M. Karasikov, H. Mustafa, A. Kahles and G. Rätsch, *Topology-based sparsification of graph annotations*, Bioinformatics 37 (Supplement 1) (2021) i169–i176, Section 2.2, Proposition 1.
