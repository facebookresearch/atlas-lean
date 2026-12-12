# Payoff difference of a two-strategy group game

In a population of `N` individuals, `j`
of which play strategy 1, groups of `d` players form, and a player of strategy 1 (2) whose
`d - 1` co-players include `k` of strategy 1 gets `a k` (`b k`). The `d - 1` co-players of a
focal individual are drawn without replacement from the other `N - 1` individuals, and the
payoff difference is `Δπ(j) = π₁(j) - π₂(j)` with
`π₁(j) = ∑_{k=0}^{d-1} h(k; N - 1, j - 1, d - 1) a k` and
`π₂(j) = ∑_{k=0}^{d-1} h(k; N - 1, j, d - 1) b k`, where
`h(k; M, K, n) = C(K, k) C(M - K, n - k) / C(M, n)` is `hypergeometricReal M K n k`.
Subtraction of natural numbers is truncated, so `j - 1 = 0` at `j = 0`.

## Sources

- C. S. Gokhale and A. Traulsen, "Evolutionary games in the multiverse", Proc. Natl. Acad. Sci. USA 107 (2010) 5500–5504, Model and Results (the payoffs by the number of co-players playing the first strategy, and their hypergeometric sampling in finite populations; the parameters of the hypergeometric law are written out here), whose notation Wu, García, Hauert and Traulsen follow (PLoS Comput. Biol. 9 (2013) e1003381, Methods and Figure 2).
