# Single-agent payment bound on a finite triangular law, carrier form

Let `μ` be `triLaw θ`
with top value `v = θ.v` and top-atom probability `q = θ.r / (θ.v + θ.r)`, or `Measure.dirac v` with
`v ≥ 0` and `q = 1` (`IsFiniteTriangularLawWith μ v q`). Let `S` be a set whose complement is
`μ`-null, and consider a single-agent mechanism with allocation `Q` in `[0, 1]` on `S`, incentive
compatible for types and reports in `S`, individually rational at every type in `S`, and payment `P`
integrable under `μ`. Types and reports outside `S` are not constrained. Then the expected payment
is at most `v * q * Q v`, where `Q v` is the allocation at the top value, not the sale probability.

## Sources

- Jin, Lu, Tang and Xiao, “Tight revenue gaps among simple mechanisms”, *SIAM J. Comput.* 49(5) (2020), 927–958; arXiv:1804.00480v2, Appendix B, proof of Lemma 1. For `v > 0` and `0 < q < 1`, a value in `(0, v)` has virtual value `-v q / (1 - q)` and the top atom has virtual value `v`. For one buyer the paper obtains optimal revenue `v q`, attained by posting `v`. Here that virtual-value calculation gives the allocation-dependent payment bound `v q Q(v)`; the paper does not state this bound for arbitrary mechanisms. For `q = 1`, individual rationality at the deterministic value `v` gives the bound directly, including at `v = 0`.
