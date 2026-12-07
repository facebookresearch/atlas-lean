# Moment equations and outer SDP approximation for stationary solutions of the chemical master equation

**Moment equations and outer SDP approximation for stationary solutions of the chemical
master equation.** Consider a stochastic reaction network `crn` with `n` species and `m` reactions,
whose propensities `a_j` are nonnegative and vanish unless the reactants of reaction `j` are present
(the fields of `StochasticCRN`), on a state space `S ⊆ ℕ^n` closed under firing a reaction with
nonzero propensity, the operative content of the source's conservative rate matrix. On `S` the
propensities are rational, `a_j = b_j / s`, with polynomials `b_j` of degree at most `d_b` and a
common denominator `s`, positive on `S`, of degree at most `d_s ≤ d`. Let `π` be a stationary
solution (`πQ = 0`, `IsStationarySolution`) with finite rational moments `z_β = ⟨x^β/s⟩` for
`|β| ≤ d + 1` (Assumption 1), and assume the source's degree claim `deg g_α = |α| + d_b - 1`,
in the form that `g_α` has no coefficient beyond degree `d` when `|α| + d_b ≤ d + 1`.
Then the rational-moment vector `z` satisfies the moment equations
`z^T g_α = 0` for `|α| ≤ d - d_b + 1` (Lemma 3) and lies in the spectrahedron `E^d` (Lemma 5).

## Sources

- Juan Kuntz, Philipp Thomas, Guy-Bart Stan and Mauricio Barahona, "Bounding the stationary distributions of the chemical master equation via mathematical programming", The Journal of Chemical Physics 151 (2019), 034109, https://doi.org/10.1063/1.5100670; numbering as in arXiv:1702.05468v4, https://arxiv.org/abs/1702.05468v4: Assumption 1, Lemmas 3 and 5.
