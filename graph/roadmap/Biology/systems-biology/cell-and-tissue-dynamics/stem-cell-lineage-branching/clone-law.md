# Clone Law

Law of the noise driving the clone-size walk, for `r > 0`: an i.i.d. sequence of steps
`(ξ, E)` on `CloneNoise N`, where `ξ : Fin (N + 1) → Fin (N + 1)` has independent coordinates,
`ξ k` distributed as row `k` of the jump matrix of `cloneSizeRateMatrix N r` (`k - 1` or `k + 1`
with probability `1/2` each for `0 < k < N`, and `ξ k = k` for `k = 0` and `k = N`), and `E` is
an independent rate-1 exponential clock.
