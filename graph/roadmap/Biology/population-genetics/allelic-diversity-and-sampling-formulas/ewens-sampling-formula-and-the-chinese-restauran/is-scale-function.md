# Is Scale Function

`W` is **the scale function** of the lifespan measure `Λ`: `W` is continuous on `[0, ∞)`, and
for every `x > 0` such that the Laplace exponent `ψ` is positive on `[x, ∞)`, that is for every
`x` larger than the largest root of `ψ`, `W` has the Laplace transform `1 / ψ(x)` at `x`
(`HasLaplace`: `r ↦ e^{-x r} W(r)` is integrable on `(0, ∞)` and
`∫_0^∞ e^{-x r} W(r) dr = 1 / ψ(x)`; Champagnat and Lambert 2012, Section 2). The
Laplace transform determines `W` on `[0, ∞)` up to a null set, and continuity singles out the
scale function: by the same section, `W(x) = exp (b ∫_0^x P(J > s) ds)`, with `J` the
extinction time of the population. The values of `W` on `(-∞, 0)` are not constrained.
