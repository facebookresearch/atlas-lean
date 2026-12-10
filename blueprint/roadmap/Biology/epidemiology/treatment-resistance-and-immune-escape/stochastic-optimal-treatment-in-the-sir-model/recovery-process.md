# Recovery Process

The treatment recovery rate `kbar + ouPathSolution κ σk (kinit - kbar) (fun u => B u ω) t`: the
pathwise Ornstein–Uhlenbeck process with mean-reversion rate `κ`, volatility `σk`, long-run mean
`kbar` and initial value `kinit`, driven by the path of `B`, that is
`kbar + e^{-κt} (kinit - kbar) + σk (B t ω - e^{-κt} B 0 ω - κ ∫_0^t e^{-κ(t-u)} B u ω du)`.
