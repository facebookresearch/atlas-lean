# Is Gillespie Wright Fisher Solution

`W` solves the **martingale problem for the Gillespie–Wright–Fisher generator** with
parameters `m, sp, sm, vp, vm, θp, θm` (`gillespieWrightFisherGenerator`), with respect to the
filtration `ℱ` and the measure `μ`: `W` takes values in `[0, 1]`, has continuous paths, is
adapted to `ℱ`, and for every `C²` function `f : ℝ → ℝ` the process
`f (W t) - f (W 0) - ∫₀ᵗ gillespieWrightFisherGenerator m sp sm vp vm θp θm f (W s) ds` is an
`ℱ`-martingale.
