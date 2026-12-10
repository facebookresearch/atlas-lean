# The scan decides lexicographic minimality

For $k \ne 0$ and every word `x` of length $k$
over `Fin σ`, `(lexScan x).1 = true` exactly when `toLex x ≤ toLex y` for every rotation
`y ∈ tupleRotationOrbit x`.

## Sources

- D. Pellow, L. Pu, B. Ekim, L. Kotlar, B. Berger, R. Shamir and Y. Orenstein, *Efficient minimizer orders for large values of k using minimum decycling sets*, Genome Research 33 (2023), 1154–1161, Methods, Decycling-set-based minimizer orders, proof of Proposition 1 (lines 9–15 of Algorithm 1).
