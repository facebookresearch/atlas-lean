# Transition density of the Wright–Fisher diffusion with diploid selection

This node covers representations of the transition density of the Wright–Fisher diffusion with recurrent
mutation and arbitrary diploid selection. Song and Steinrücken (2012) find the eigenvalues and
eigenfunctions of the generator of this diffusion, which gives a spectral representation of the
transition density and, as a by-product, the rate of convergence to the stationary distribution under
mutation–selection balance. Barbour, Ethier and Griffiths (2000) obtain, by duality, an expansion of the
transition function of the reversible $K$-allele diffusion with selection.

## Depends on

- [Speed weight for the Wright–Fisher diffusion with diploid selection](diploid-selection-speed-weight.md)

## Proof depends on

- [Orthogonality of diploid Wright–Fisher eigenfunctions in the speed weight](diploid-selection-eigenfunction-orthogonality.md)
- [Orthonormal normalization of shifted Jacobi polynomials](jacobi-and-gegenbauer-polynomials-on-0-1.md)

## Expansion


The [neutral Jacobi series](jacobi-series-of-the-mutation-transition-density.md) describes the mutation-only kernel. For the selected generator, the speed weight and the orthogonality of eigenfunctions satisfying the boundary conditions set up the weighted spectral problem. It remains to construct the selected eigenvalues and eigenfunctions from the neutral Jacobi basis, justify convergence of the series for positive times and identify its sum with the transition kernel, and obtain the rate of convergence to stationarity.

## Sources

- Y. S. Song and M. Steinrücken, "A simple method for finding explicit analytic transition densities of
  diffusion processes with general diploid selection", Genetics 190 (2012), 1117–1129,
  <https://doi.org/10.1534/genetics.111.136929>.
- A. D. Barbour, S. N. Ethier and R. C. Griffiths, "A transition function expansion for a diffusion model
  with selection", Annals of Applied Probability 10 (2000), 123–162,
  <https://doi.org/10.1214/aoap/1019737667>.
