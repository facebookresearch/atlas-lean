# The factors of Eq. (6) at their maxima (proof of Proposition 1)

For a mutation tree `T`,
fitnesses `F`, `ε` with `0 ≤ ε < 1`, `θ, ν : ℝ`, a list `L` of events with `0 ∉ L`, event times
`t`, a sampling time `τ`, rates `Θ`, spacings `d` and counts `a` with `0 < ∑ k, a k`:
`partialLikelihood T F t ε θ ν L τ Θ d a` is at most the product of
`timeLikelihood Θ fun j => ⌊((1 / Θ j).toNNReal : ℝ)⌋₊`, `rateLikelihood θ ν fun _ => θ` and
`multinomialReal (∑ k, a k) (fun k => a k / ∑ l, a l) a`.

## Sources

- Skums, Tsyvina and Zelikovsky, Bioinformatics 35 (2019) i398–i407, Eq. (6) and the proof of Proposition 1 (derived correction).
