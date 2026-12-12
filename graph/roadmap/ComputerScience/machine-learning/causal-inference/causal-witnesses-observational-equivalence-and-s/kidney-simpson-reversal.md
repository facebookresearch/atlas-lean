# Simpson reversal in the kidney-stone data

In the three-node Bayesian network encoding the
kidney-stone data of Charig et al. (700 patients; node values: large stone, treatment B, success),
treatment B has the higher aggregate success rate, $289/350 > 273/350$, while treatment A has the
higher success rate in each stratum: $27/29 > 13/15$ for small stones and $192/263 > 11/16$ for
large stones. The six rates are the values computed by `kidney_aggregate_B`, `kidney_aggregate_A`,
`kidney_small_A`, `kidney_small_B`, `kidney_large_A` and `kidney_large_B`.

## Sources

- C. R. Charig, D. R. Webb, S. R. Payne and J. E. A. Wickham, "Comparison of treatment of renal calculi by open surgery, percutaneous nephrolithotomy, and extracorporeal shockwave lithotripsy", *British Medical Journal* 292 (1986), 879–882, doi:10.1136/bmj.292.6524.879.
- S. A. Julious and M. A. Mullee, "Confounding and Simpson's paradox", *British Medical Journal* 309 (1994), 1480–1481, doi:10.1136/bmj.309.6967.1480 (two-arm success counts by stone size).
