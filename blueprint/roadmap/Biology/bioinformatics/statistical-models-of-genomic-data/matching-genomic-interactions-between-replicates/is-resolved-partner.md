# Ambiguity resolution

**Ambiguity resolution** (IDR2D, Eq. (1)). The interaction `j` of replicate 2 is the resolved
partner of the interaction `i` of replicate 1 when it corresponds to `i` within the gap `g` and its
ambiguity-resolution value `f i j` is minimal among the interactions of replicate 2 that
correspond to `i`:

`j ∈ argmin_{j' ∈ O(i)} f i j'`, where `O(i) = {j' | Corresponds g (x₁ i) (x₂ j')}`.

Here `x₁` and `x₂` give the anchors of the interactions of the two replicates. The source's three
choices of `f` are the genomic distance between the anchor midpoints, the additive inverse of the
relative anchor overlap, and the sum of the ranks of the two interactions.
