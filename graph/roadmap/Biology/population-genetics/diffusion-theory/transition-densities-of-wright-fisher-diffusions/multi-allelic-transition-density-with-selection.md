# Transition density of the multi-allelic Wright–Fisher diffusion with selection

This node covers transition-function expansions for the multi-allelic Wright–Fisher diffusion with
selection. Barbour, Ethier and Griffiths (2000) find by duality an expansion of the transition function
of the reversible $K$-allele diffusion model; with selection it depends on the law at time $t$ of a
$K$-type birth-and-death process started at infinity. Steinrücken, Wang and Song (2013) find the
eigenvalues and eigenfunctions of the generator for an arbitrary number of alleles under general diploid
selection and recurrent parent-independent mutation, which gives a spectral representation of the
transition density.

## Expansion

Build from the linked biallelic selected-diffusion case. For general $K$, the differential eigenvalue problem is stated for a specified symmetric realization, and the differential action on tilted Jacobi functions is stated separately. Specify and justify the diffusion generator realization, including its boundary domain. To obtain the sparse left matrix eigenvalue equation, establish the neutral Jacobi eigenvalue formula, the weighted basis properties, and the coordinate-multiplication recurrence used in the reduction. State the resulting transition-density spectral series and justify its convergence for positive times, specifying the mode of convergence and the spatial scope. Separately state the duality expansion and construct the $K$-type birth-and-death process, including its entrance law from infinity.

## Depends on

- [Multi-allelic Wright–Fisher generator with diploid selection](multi-allele-selection-generator.md)
- [Differential eigenvalue problem for the selected Wright–Fisher generator](selected-wright-fisher-eigenproblem.md)

## Proof depends on

- [Transition density of the Wright–Fisher diffusion with diploid selection](transition-density-with-diploid-selection.md)
- [Exponentially tilted Jacobi functions on the allele-frequency simplex](tilted-multivariate-jacobi-functions.md)
- [Generator action on a tilted Jacobi function](selected-generator-on-tilted-jacobi.md)

## Sources

- A. D. Barbour, S. N. Ethier and R. C. Griffiths, "A transition function expansion for a diffusion model
  with selection", Annals of Applied Probability 10 (2000), 123–162,
  <https://doi.org/10.1214/aoap/1019737667>.
- M. Steinrücken, Y. X. R. Wang and Y. S. Song, "An explicit transition density expansion for a
  multi-allelic Wright–Fisher diffusion with general diploid selection", Theoretical Population Biology
  83 (2013), 1–14, <https://doi.org/10.1016/j.tpb.2012.10.006>.
