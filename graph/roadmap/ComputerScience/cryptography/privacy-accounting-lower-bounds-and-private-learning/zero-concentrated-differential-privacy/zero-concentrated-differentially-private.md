# Zero Concentrated Differentially Private

A probability mechanism is `ρ`-zero-concentrated differentially private when `ρ ≥ 0`
and its Rényi divergence is at most `ρ * α` on every ordered neighbouring pair, for every
real `α > 1` (Bun and Steinke, *Concentrated Differential Privacy: Simplifications,
Extensions, and Lower Bounds*, TCC 2016, arXiv:1605.02065, Definitions 1.1 and 1.2).
The divergence in `RenyiDifferentiallyPrivate` is infinite without absolute continuity.
Bun and Steinke, Definition 1.1, take datasets differing in one entry and define `ρ`-zCDP as
`(0, ρ)`-zCDP; here the neighbouring relation `Adj` is a parameter.
