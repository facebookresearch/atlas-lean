# Green function of the sweep diffusion conditioned to fix

With `S = sweepScale α h`,
`S' = sweepScaleDensity α h` and `σ²(ξ) = ξ (1 - ξ)`, for `x ≤ ξ`

`G*(x, ξ) = 2 (S(1) - S(ξ)) S(ξ) / (S(1) σ²(ξ) S'(ξ))`,

and for `x > ξ`

`G*(x, ξ) = 2 (S(1) - S(x)) S(ξ)² / (S(1) σ²(ξ) S'(ξ) S(x))`.

A zero denominator gives the value `0`.

## Sources

- G. Ewing, J. Hermisson, P. Pfaffelhuber and J. Rudolf, *Selective sweeps for recessive alleles and for other modes of dominance*, J. Math. Biol. 63 (2011) 399–431, arXiv:1005.5536, equation (6.3).
