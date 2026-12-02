# Anc Prob per Label Core

Core identity. Let the addresses `addr` be injective with every
`addr i < N`, and let the ancilla satisfy `0 < anc < N` and `addr i ≠ anc`
for every `i`. On a state with a clean ancilla (zero amplitude at every basis
state whose ancilla bit is `1`), the weight of the answer ancilla reading `1`
after the core is `(sqNorm ψ - σ ⟨ψ|P_emb|ψ⟩) / 2`, where `σ = -1` when `neg`
holds and `σ = 1` otherwise; it is a probability when `sqNorm ψ = 1`.
