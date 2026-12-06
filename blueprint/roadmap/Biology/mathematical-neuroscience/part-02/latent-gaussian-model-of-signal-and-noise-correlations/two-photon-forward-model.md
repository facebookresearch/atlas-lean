# Two Photon Forward Model

Forward model of two-photon calcium imaging (Rupasinghe et al. 2021, Methods). Frames
are indexed by `Fin T` (the page's `t = 1, …, T`), trials by `Fin L`, neurons by `Fin N`
and stimulus dimensions by `Fin M`. Fluorescence `y_{t,l}` is `N`-dimensional and the
observation matrix is `A ∈ ℝ^{N×N}` (the source's model). Calcium `z` is indexed by
`Fin (T + 1)`: `z 0` is the initial frame and `z t.succ` is frame `t + 1`. The stimulus
`s` is deterministic (a fixed, repeated sequence); `y`, `z`, `n`, `x`, `w` are random
variables on `(Ω, μ)`. The positive semidefiniteness of `Σw` and `Σx` is the source's
implicit condition for `w` and `x` to be genuinely Gaussian.
