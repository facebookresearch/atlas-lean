# Privacy-loss characterization of zCDP

For probability mechanisms on row datasets,
`ρ`-zCDP is equivalent to `0 ≤ ρ` together with absolute continuity and
`E[exp ((α - 1) * Z)] ≤ exp ((α - 1) * α * ρ)` for every ordered neighbouring pair and
every real `α > 1`, where `Z = llr (M S) (M S')` is sampled under `M S`
(Bun and Steinke, *Concentrated Differential Privacy: Simplifications, Extensions, and
Lower Bounds*, TCC 2016, arXiv:1605.02065, Definitions 1.1, 1.2 and 2.1).
Here `hammingAdj S S'` together with `S ≠ S'` means exactly one differing entry.
Probability normalization is explicit. Absolute continuity preserves the infinite-divergence
case, and a nonnegative extended integral represents the expectation even when it diverges.
The bound is the Gaussian moment bound with mean `ρ` and variance `2 * ρ` only on this
one-sided range; no condition at negative moment parameters is asserted.
