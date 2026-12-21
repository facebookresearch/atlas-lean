# Model Identities

For an allele law `p` with `a = p true`, `b = p false` (alleles A and B) and an error law
`error` with `ε = error true` and `e j = ε ^ j * (1 - ε) ^ (4 - j)`: `a + b = 1` and `0 ≤ ε ≤ 1`;
the error-added frequency of B is `f_B = (1 - ε) * b + ε * (1 - b) = b * (1 - 2 * ε) + ε`, so
`b = (f_B - ε) / (1 - 2 * ε)` when `1 - 2 * ε ≠ 0`; a pattern of `j` errors among a pair's four
observed alleles has probability `e j`; without errors, the IBD genotype-pair probabilities are
`a ^ 3` for (AA, AA), `a ^ 2 * b` for (AA, AB), `a * b` for (AB, AB), `0` for (AA, BB), `a * b ^ 2`
for (AB, BB) and `b ^ 3` for (BB, BB); with errors they are
`e 0 * a ^ 3 + 2 * e 1 * a ^ 2 * b + e 2 * a * b + 2 * e 3 * a * b ^ 2 + e 4 * b ^ 3` for (AA, AA),
`e 0 * a ^ 2 * b + (e 1 + 3 * e 2) * a * b + 2 * e 1 * a ^ 3 + e 3 * (a * b + 2 * b ^ 3) + e 4 * a *
b ^ 2` for (AA, AB), `(e 1 + e 2 + e 3) * a * b + e 2 * (a ^ 3 + b ^ 3)` for (AA, BB) and
`(e 0 + 4 * e 1 + 2 * e 2 + 4 * e 3 + e 4) * a * b + 4 * e 2 * (a ^ 3 + b ^ 3)` for (AB, AB), and
they are unchanged when the two individuals are swapped, or when the allele labels are exchanged in
both genotypes and in `p`; the observed genotype probabilities are `f_A ^ 2`, `2 * f_A * f_B` and
`f_B ^ 2`, and a pair's non-IBD probability is the product of its two genotype probabilities.
