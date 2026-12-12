# Raw Deviation

The raw weighted accessibility deviation
`y_{jk} = (∑_i x_{ij} g_{ik} - ∑_i e_{ij} g_{ik}) / ∑_i e_{ij} g_{ik}` of sample `j` for
trait `k`, with the expected counts `E` passed explicitly (instantiated as `expectedCounts X`).
Meaningful for nonnegative weights with `∑_i e_{ij} g_{ik} > 0` (required by `gchromVAR` as
`hG` and `hdenom`); a zero denominator gives `0` by Lean's convention `x / 0 = 0`.
