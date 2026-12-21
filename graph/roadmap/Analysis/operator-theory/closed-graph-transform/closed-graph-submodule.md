# Closed Graph Submodule

Let `𝕜` be a normed field, let `H` and `K` be normed spaces over `𝕜`, and let
`A : H →ₗ.[𝕜] K` be a partial linear map. The submodule `closedGraphSubmodule A` is the
pullback of `A.graph` along the canonical equivalence from `WithLp 2 (H × K)` to `H × K`.
This construction works for every `A`. With the additional hypothesis `A.IsClosed`,
`closedGraphSubmodule_isClosed` proves that the submodule is closed.
