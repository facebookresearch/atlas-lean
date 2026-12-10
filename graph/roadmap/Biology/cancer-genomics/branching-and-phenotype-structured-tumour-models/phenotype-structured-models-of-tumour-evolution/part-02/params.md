# Parameters of the five-compartment ER-positive breast cancer model

The twenty-five
parameters of the model of normal cells, tumor cells, immune cells, estrogen and an immunotherapy
agent (`IsSolution`), all non-negative, with a positive estrogen clearance rate `θ` and an
endocrine-therapy efficacy `k ≤ 1`, so `k ∈ [0, 1]`. The half-saturation constants `o`, `g`,
`j_M` and `ξ` may be `0`.

## Sources

- H. Akil and N. Idrissi Fatmi, arXiv:2205.11974: Section II introduces these parameters in the model (1) and describes the terms they enter, Remark 1 takes them non-negative, and Section III.B takes them positive. The reading of `k` as an efficacy and the bound `k ≤ 1` are not stated in the cited source.
