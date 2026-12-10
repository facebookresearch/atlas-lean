# Pderiv aeval

Chain rule for substituting a finite family of multivariate polynomials into a polynomial: the derivative in `j` of `q(P)` is the sum over `i` of the substituted `i`th derivative of `q` times the `j`th derivative of `P i`.
A complex-coefficient version appears in the upstream formalization of Fan, Huang, Bao,
Zhuan-Sun and Li's paper *The spectral symmetry of weakly irreducible nonnegative tensors and
connected hypergraphs* (arXiv:1704.08799v3),
`FormalizedPapers/LinearAlgebra/FanEtAl2017/TensorSpectralSymmetry/Main.lean`.
