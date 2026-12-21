# Fourier complexity after fixing input bits

Keep the coordinates in $J$ free and fill
the remaining positions from a fixed string. Each surviving coefficient is a signed sum of
the original coefficients whose frequencies intersect $J$ in its index. Neither the spectral
one-norm nor the number of nonzero coefficients can increase under this operation.

## Sources

- R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1), May 2021 edition, Proposition 3.21, p. 76, gives the restriction formula for Fourier coefficients. Exercise 3.7, p. 86, asks for monotonicity of Fourier sparsity and spectral one-norm under restriction. Those two inequalities are proved here.
