# The ideal of index `N` in `ℤ + n 𝓞_K`

Let `K` be a number field, `N ≥ 1` and `𝒩` an
ideal of `𝓞 K` such that `𝓞 K ⧸ 𝒩` is cyclic of order `N`. Let `n` be a natural number prime to
`N`, let `𝒪_n = ℤ + n 𝓞 K` be the subalgebra `NumberField.orderOfConductor K n` and let
`𝒩_n = 𝒩 ∩ 𝒪_n` be the preimage of `𝒩` in `𝒪_n`. Then `𝒪_n ⧸ 𝒩_n ≃+* ZMod N`, and `𝒩_n` is
invertible: it is a unit in the monoid of fractional ideals of `𝒪_n` in `K`. For `n ≥ 1`, `𝒪_n`
is an order of `K` (`NumberField.isOrder_orderOfConductor`), of conductor `n 𝓞 K` when
`[K : ℚ] ≥ 2` (`NumberField.conductorIdeal_orderOfConductor`), the source's order of conductor `n`.

The source states this for an imaginary quadratic field `K` and `n ≥ 1`; neither hypothesis is
used here (for `n = 0` coprimality forces `N = 1`, so `𝒩_n = 𝒪_n`). Neither `N ≥ 1` nor
coprimality is needed for the quotient (`orderOfConductor.nonempty_quotient_ringEquiv_zmod`).

## Sources

- B. H. Gross, *Kolyvagin's work on modular elliptic curves*, in *L-functions and arithmetic* (Durham, 1989), London Math. Soc. Lecture Note Ser. 153, Cambridge Univ. Press, 1991, 235–256, §3, p. 238 ("The ideal $\mathcal{N}_n = \mathcal{N} \cap \mathcal{O}_n$ is an invertible $\mathcal{O}_n$-module with $\mathcal{O}_n/\mathcal{N}_n \simeq \mathbb{Z}/N\mathbb{Z}$").
