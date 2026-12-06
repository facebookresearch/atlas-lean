# The spatial mutation model on the torus

`IsMutationModel P L d k μ M` says that under
`P` the sets `M 0 ω, …, M (k - 1) ω ⊆ Torus L d × ℝ` of mutation opportunities are independent
Poisson point sets, `M i` with intensity `μ i • spaceTimeVolume L d`, that is rate `μ i` per unit
volume and unit time on `Torus L d × [0, ∞)`; the rate is read in `[0, ∞]` as
`ENNReal.ofReal (μ i)`, so `μ i ≤ 0` gives intensity zero. Here `M i` and `μ i` are the source's
`Π_{i+1}` and `μ_{i+1}`.

## Sources

- J. Foo, K. Leder, J. Schweinsberg, *Mutation timing in a spatial model of evolution*, arXiv:2001.01175 (2020), Section 1 and Section 4.
