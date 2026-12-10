# Single-agent payment bound on a triangular law, carrier form

For a single buyer with value
law `triLaw θ`, let `S` be a set whose complement is `triLaw θ`-null, and consider a single-agent
mechanism with allocation `Q` in `[0, 1]` on `S`, incentive compatible for types and reports in `S`,
individually rational at every type in `S`, and payment `P` integrable under `triLaw θ`. Types and
reports outside `S` are not constrained. Then the expected payment is at most `θ.v * q * Q θ.v` with
`q = θ.r / (θ.v + θ.r)`, the top-atom probability. Here `Q θ.v` is the allocation at the top
value, not the sale probability.

## Sources

- Jin, Lu, Tang and Xiao, “Tight revenue gaps among simple mechanisms”, *SIAM J. Comput.* 49(5) (2020), 927–958; arXiv:1804.00480v2, Appendix B, proof of Lemma 1. For `v > 0` and `0 < q < 1`, a value in `(0, v)` has virtual value `-v q / (1 - q)` and the top atom has virtual value `v`. For one buyer the paper obtains optimal revenue `v q`, attained by posting `v`. Here that virtual-value calculation gives the allocation-dependent payment bound `v q Q(v)`; the paper does not state this bound for arbitrary mechanisms.
