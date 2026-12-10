# Residual consistency

For every `d`, assume the row support `p d` is nonempty and `0 < v d k` for
every `k ∈ p d`. Suppose the centered log row has the common-offset form `s ω + y k ω`, as
with a common centering panel. Otherwise this decomposition is a separate assumption: fixing
or conditioning on incomplete masks does not make their centered offsets equal. If every
`y k` is square integrable with mean zero and the selected covariance sum
`∑_{j,k ∈ p d} w_dj w_dk Cov(y j,y k) → 0` for the supplied precision weights, then at each
fixed `j`, `estimatedResidual (p d) (v d) (s + y) j → y j` in probability. Its limit is the
ideal signal-plus-noise residual, not latent abundance. Unweighted signed sparsity alone does
not give the hypothesis for these weights.
