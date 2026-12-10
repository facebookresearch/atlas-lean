# Trans Ethnic Evidence

Conditional evidence from independent populations at one locus: for LD matrices `S p`,
non-centrality vectors `ncp p` and observed Z-score vectors `z p` of the populations `p < P`, and
one causal configuration `c` shared by all populations, the product over `p` of the multivariate
normal density formula `multivariateGaussianPDFReal` with mean `transEthnicMean M (S p) (ncp p) c`
and covariance `S p`, evaluated at `z p` (a density when `S p` is positive definite)
(Kichaev and Pasaniuc 2015, Equations 4 and 6).
