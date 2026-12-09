# Not noise Sensitive and noise Stable

A sequence of Boolean functions on finite cubes of positive dimensions with
`liminf Var(fₙ) > 0` cannot be both asymptotically noise sensitive and asymptotically
noise stable. Sensitivity and stability are defined above with independent coordinate
resampling and a supremum over every `n ≥ 1` for stability. Outputs are encoded as
`-1` and `1` via `cubeVal`; the `0`/`1` encoding divides covariance and variance by four,
so both asymptotic properties and the nondegeneracy condition are unchanged.

## Sources

- I. Benjamini, G. Kalai, and O. Schramm, *Noise sensitivity of Boolean functions and applications to percolation*, Publ. Math. IHÉS 90 (1999), 5–43, §1, https://doi.org/10.1007/BF02698830; C. Garban and J. E. Steif, *Noise Sensitivity of Boolean Functions and Percolation*, Cambridge University Press (2015), Chapter I, Definitions I.9 and I.10, https://doi.org/10.1017/CBO9781139924160.
