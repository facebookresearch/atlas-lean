# Two-photon forward model

**Two-photon forward model** (Rupasinghe et al. 2021, Methods). Frames are indexed by
`Fin T`, trials by `Fin L`, neurons by `Fin N` and stimulus dimensions by `Fin M`. The stimulus
`s` is a fixed sequence and `D = [d_1, …, d_N]` holds the receptive-field kernels as columns.
The fluorescence `y_{t,l} = A z_{t,l} + w_{t,l}` has observation matrix `A ∈ ℝ^{N×N}`; the
calcium `z` is indexed by `Fin (T + 1)`, with `z 0` the initial frame, and satisfies
`z_{t,l} = α z_{t-1,l} + n_{t,l}` with `0 ≤ α < 1`. The spikes take values in `{0, 1}`, and
conditionally on the latent covariates `x_{t,l}` the mean spike of neuron `j` is the logistic
rate `σ(x^{(j)}_{t,l} + d_jᵀ s_t)`. The noise `w_{t,l}` is `N(0, Σw)`, independent over frames
and trials; the covariates `x_{t,l}` are `N(μx, Σx)`, with `Σw` and `Σx` positive
semidefinite; and the per-trial bundles of covariates, noise, spikes, fluorescence and
calcium are independent across trials.
