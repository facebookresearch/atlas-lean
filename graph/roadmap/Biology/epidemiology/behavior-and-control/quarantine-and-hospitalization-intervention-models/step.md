# One step of the D-SIR model

For infection rates `B` and healing rates `D`, the state
`(x, r)` of infection and removal probabilities is sent to `(x', r')` with
`x' i = x i + (1 - x i - r i) * (B *ᵥ x) i - D i * x i` and `r' i = r i + D i * x i`.

## Sources

- Y. Yi, L. Shan, P. E. Paré and K. H. Johansson, *Edge Deletion Algorithms for Minimizing Spread in SIR Epidemic Models*, arXiv:2011.11087v1 (2020), Section 3, equations (3) and (4).
