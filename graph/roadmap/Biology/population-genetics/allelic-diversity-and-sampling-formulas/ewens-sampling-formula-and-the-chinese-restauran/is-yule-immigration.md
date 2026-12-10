# The Yule process with immigration

**The Yule process with immigration** of immigration rate `θ` and unit per-capita birth rate
(the birth process with immigration of da Silva, Jamshidpey and Tavaré 2024), given by
its driving random variables under `P`: the interarrival times `T i` of the immigrants have the
exponential law of rate `θ`; the holding time `E k j`, the time family `k` (founded by the
immigrant arriving at `T 0 + ⋯ + T k`) spends with `j + 1` members before its next birth, has the
exponential law of rate `j + 1`; and all of them, `T i` and `E k j` for all `i`, `k`, `j`, are
independent (one independent family indexed by `ℕ ⊕ ℕ × ℕ`). So the immigrants arrive at the
points of a Poisson process of rate `θ` (`IsYuleImmigration.isPoissonProcess_count`), and each
founds a family that grows, independently of the other families and of the arrivals, as a Yule
process with unit per-capita birth rate, given by its holding times (the construction of a pure
birth process from exponential holding times, Karlin and Taylor 1975, ch. 4). Meaningful for
`0 < θ`: the exponential law `expMeasure 0` is the zero measure, no probability law.
