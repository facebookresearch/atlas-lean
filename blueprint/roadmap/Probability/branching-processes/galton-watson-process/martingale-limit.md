# Martingale Limit

The limit `W = lim_{t → ∞} e^{-λ t} N(t)` of the size `N(t)` of the density-independent
population process with rates `rate` (`size (fun _ ↦ rate)`), where `λ = growthRate rate`; it
takes a junk value (`limUnder`) where the limit does not exist. For rates of finite mean,
`∑ i, i * rate i < ∞`, the limit exists almost surely, a classical result (Athreya and Ney 1972)
that Cheek (2022, §3.1) recalls for his intrinsic rates, which have finite mean
(`IsGeneralizedLogistic.tsum_mul_ne_top`).
