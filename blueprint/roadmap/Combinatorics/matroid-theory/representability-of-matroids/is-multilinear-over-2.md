# Multilinear matroid over a field

**Multilinear matroid over a field** (Kühne and Yashfe, *On entropic and almost
multilinear representability of matroids*, Definition 2.2 of arXiv:2206.03465v3). A finite
matroid `M` with ground set `E` and rank function `r` is multilinear over `F` if there are
an integer `c ≥ 1`, a vector space `V` over `F` and subspaces `W e ⊆ V` for `e ∈ E` such
that `r(S) = (1/c) dim (∑_{e ∈ S} W e)` for all `S ⊆ E`, stated multiplicatively as
`c * r(S) = dim (∑_{e ∈ S} W e)` to avoid division. The span of the ground-set subspaces
is required to be finite-dimensional so that `finrank` agrees with the source's
dimensions.
