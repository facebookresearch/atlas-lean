# Sequential regional vaccination schedule

With `K` regions, region `k` is vaccinated at
rate `K v` (a fraction of the region's population per unit time) for
`t ∈ Icc ((k - 1) T / K) (k T / K)`, and not at all otherwise: `sequentialRate K v T k t` is
`K v` if `(k - 1) T / K ≤ t ≤ k T / K` and `0` otherwise. So the switching times are
`t_k = k T / K`, and for `T ≥ 0` the regions are vaccinated one after another in rounds of equal
length `T / K`. The regions are `k = 1, …, K`, and the intervals are closed. A division by
`K = 0` follows Lean's convention `x / 0 = 0`.

## Sources

- X. Zhang et al. (2022), Section 3 ("SIR model with regions and mutations"): under spatial vaccination `v_k(t) = v K` for `t_{k-1} ≤ t ≤ t_k`, and `v_k(t) = 0` otherwise; Section 1 ("Illustrative example"): three regions vaccinated in three rounds of four months each instead of one year.
