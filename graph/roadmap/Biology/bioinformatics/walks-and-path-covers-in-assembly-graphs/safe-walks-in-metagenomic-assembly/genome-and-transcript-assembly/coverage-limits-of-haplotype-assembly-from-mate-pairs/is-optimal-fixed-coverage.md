# Is Optimal Fixed Coverage

Optimal coverage for allele-error probability `p` with exactly `⌊(c ± ε) n log n⌋₊` reads:
for every `0 < ε < 1`, eventually the lower count is insufficient and the upper count is
sufficient, with success probability at least `1 - ε`. This uses a
fixed count, whereas `IsOptimalCoverage` uses a Poisson count of mean `c (n - 1) log n`.

## Sources

- Kamath, Şaşoğlu and Tse, arXiv:1502.01975 v1, Section III.
