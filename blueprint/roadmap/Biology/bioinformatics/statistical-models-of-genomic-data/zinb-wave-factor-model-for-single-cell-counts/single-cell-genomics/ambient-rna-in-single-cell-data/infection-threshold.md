# Infection threshold

For `N` trials, success probability `p` and level `f`, the number
`criticalCount N p f - 1` (truncated subtraction), where `criticalCount N p f` is the least
`m` with `∑_{m ≤ i ≤ N} C(N, i) pⁱ (1 − p)^(N − i) ≤ f`, and `0` when there is no such `m`.

## Sources

- D. J. Kotliar, A. E. Lin, J. Logue et al., Cell 183 (2020) 1383–1401, STAR Methods, "Detection of EBOV infected cells", https://doi.org/10.1016/j.cell.2020.10.002.
