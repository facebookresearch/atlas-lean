# Finite-difference scheme for the multi-population diffusion in dadi

The [expected joint site-frequency spectrum and its Poisson likelihood](../expected-joint-allele-frequency-spectrum-and-poisson-likelihood.md) require the density of derived mutations, which solves the [multi-population diffusion](../multipopulation-diffusion-with-migration-and-admixture.md). Gutenkunst, Hernandez, Williamson and Bustamante (2009, Methods) compute it numerically: the forward diffusion equation is solved by a finite-difference scheme on a nonuniform grid, inspired by the method of Chang and Cooper (compare [conservative schemes for the forward equation](../../numerical-analysis-of-wright-fisher-equations/conservative-schemes-for-the-forward-equation.md)). Each spectrum entry computed this way is then extrapolated to an infinitely fine grid, as [three-grid quadratic extrapolation of a spectrum entry](three-grid-extrapolation-of-a-spectrum-entry.md) defines.

## Depends on

- [Multi-population diffusion for the joint allele-frequency density](../multipopulation-diffusion-with-migration-and-admixture.md)

## Expansion

1. The finite-difference discretization on a nonuniform grid (Text S1, §§2.1 and 2.3), and its error.

## Sources

- R. N. Gutenkunst, R. D. Hernandez, S. H. Williamson and C. D. Bustamante, Inferring the joint demographic history of multiple populations from multidimensional SNP frequency data, PLoS Genet. 5 (2009), e1000695, Methods (Numerics), and its supporting information Text S1, §2.1 (Finite-difference scheme) and §2.3 (Non-uniform grid). <https://doi.org/10.1371/journal.pgen.1000695>
