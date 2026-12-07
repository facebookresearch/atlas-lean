# Drift of the sweep diffusion conditioned to fix

For `x ≠ 0`,
`μ*(x) = μ(x) + x (1 - x) S'(x) / S(x)` with `μ = sweepDrift α h`, `S = sweepScale α h` and
`S' = sweepScaleDensity α h`, the formula `μ + σ² u' / u` of a Doob transform with
`σ²(x) = x (1 - x)` and `u = S`. At `x = 0` the value is `1`.

## Sources

- G. Ewing, J. Hermisson, P. Pfaffelhuber and J. Rudolf, *Selective sweeps for recessive alleles and for other modes of dominance*, J. Math. Biol. 63 (2011) 399–431, arXiv:1005.5536, Definition 2.1 and equation (6.2); S. Karlin and H. M. Taylor, *A Second Course in Stochastic Processes*, Academic Press (1981), Chapter 15.
