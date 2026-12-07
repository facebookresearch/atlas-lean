# Theorem 1 (cost), Corollary 1: linear time

For every parameter value, the term evaluating
`L(θh, θc, β | Z^h, Z^t)` performs exactly `14 k + 22 l + 1` arithmetic operations on `k` healthy
and `l` tumour read pairs (each healthy factor costs `13`, each tumour factor `21`, one
multiplication per factor accumulates the product, and one more joins the two products), so the
likelihood is evaluated in `O(k + l)` arithmetic operations once the per-read inputs are computed.

## Sources

- Köster et al., Genome Biology 21 (2020), 98, "Foundation of the approach", Theorem 1; Methods, "Statements", Corollary 1.
