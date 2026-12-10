# Infinite Sites F4

The statistic `f4(X, Y; U, V)` of the sample sets `X, Y, U, V` genotyped at the `G = |L|`
sites, for the mutation counts `n`, under the infinite-sites model. A mutation on `a` at `ℓ` is
carried by exactly the samples that inherit from `a` at `ℓ`, so it is a segregating site at which
the alternate allele has frequency `F_X(a, ℓ)` in `X`. Under infinite sites every mutation is a
site of its own and the other genotyped sites are monomorphic, contributing `0`; so
`f4 = (1/G) ∑_ℓ (p_X(ℓ) - p_Y(ℓ)) (p_U(ℓ) - p_V(ℓ))` is Patterson's `f4` of the frequencies `F`
against the mutation measure scaled by `1/G`, that is `(1/G) ∑` over the mutations of
`(F_X - F_Y) (F_U - F_V)` (`infiniteSitesF4_eq_sum`). When at most one mutation falls at each
site this is literally the per-site formula (`infiniteSitesF4_eq_sum_alleleFreq`).
