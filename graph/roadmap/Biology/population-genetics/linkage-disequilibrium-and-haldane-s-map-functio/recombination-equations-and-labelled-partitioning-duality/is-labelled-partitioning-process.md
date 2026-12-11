# Is Labelled Partitioning Process

`K` is a Markov semigroup of kernels on labelled partitions satisfying the first-event
equation. For `t ≥ 0`, every labelled partition `σ` and every bounded measurable `F`, let `λ` be
the number of blocks of `σ` times the sum of all partition rates. Then
`∫ F dK_t(σ) = e^{-λ t} 𝔼_t F(σ) + ∫_0^t e^{-λ s} 𝔼_s G_{t-s}(σ) ds`, with the integrand
integrable on `[0, t]`. Here `𝔼_s` moves the label of each block independently by `Y s` and keeps
the partition. `G_r(η)` is the sum, over blocks `A` of `η` and partitions `B`, of
`ρ B ∫ F dK_r(η')`, where `η'` is `η` with `A` split by `B`: the piece in the block of `B`
containing `i` keeps `A`'s label and the other pieces get `empty`. Every block/partition pair
counts, including events that leave the unlabelled partition unchanged. This is the
transition-law version of Definition 3.6 and Appendix A.
