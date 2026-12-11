# Green function of the diffusion conditioned to explode

With `S^Y = explosionScale`,
for `x ≤ ξ`

`G^{Y,*}(x, ξ) = (4 / √π) (∫_ξ^∞ e^{-η²} dη) S^Y(ξ) / (ξ e^{-ξ²})`,

and for `x > ξ`

`G^{Y,*}(x, ξ) = (4 / √π) (∫_x^∞ e^{-η²} dη) S^Y(ξ)² / (ξ e^{-ξ²} S^Y(x))`.

A zero denominator gives the value `0`.

## Sources

- G. Ewing, J. Hermisson, P. Pfaffelhuber and J. Rudolf, *Selective sweeps for recessive alleles and for other modes of dominance*, J. Math. Biol. 63 (2011) 399–431, arXiv:1005.5536, Remark 6.2, equation (6.5).
