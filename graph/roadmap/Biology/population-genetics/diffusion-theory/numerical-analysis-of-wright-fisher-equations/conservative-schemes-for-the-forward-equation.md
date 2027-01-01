# Conservative schemes for the forward equation

This page covers a research target: an explicit grid scheme for the forward equation of the Wright–Fisher diffusion with proofs that it preserves nonnegativity, that it conserves total mass including the mass absorbed at the endpoints, and that it treats the influx of new mutations correctly. A numerical plot is not a proof of these properties.

## Depends on

- [The forward equation for the probability law, including the atoms at loss and fixation](../../../../Probability/stochastic-calculus/fokker-planck-equation/forward-equation-as-a-measure-equation.md)
- [The forward equation and mutation influx condition for the allele frequency spectrum](../poisson-random-field-model/frequency-spectra-and-demographic-inference/forward-equation-for-the-frequency-spectrum.md)
- [Wright's stationary density solves the zero-flux equation](../construction-and-markov-properties-of-wright-fisher/wright-fisher-diffusion/deriv-flux-wright-density.md)

## Expansion

Fix the scheme and the treatment of the endpoints and of mutation influx, then state and prove nonnegativity and conservation, each as a page of its own.

- Preservation of nonnegativity in the interior and at both endpoints, with any restrictions on the grid and time step stated.
- Conservation of total mass, specifying how the grid values represent interior mass and how the balance distinguishes absorption at each endpoint from external input.
- A precise mutation influx condition and a proof that the amount and placement of new mutations in each update meet it.

## Sources

- R. N. Gutenkunst, R. D. Hernandez, S. H. Williamson and C. D. Bustamante, Inferring the joint demographic history of multiple populations from multidimensional SNP frequency data, *PLoS Genet.* 5 (2009), e1000695, <https://doi.org/10.1371/journal.pgen.1000695> (a grid scheme for the forward equation).
- T. Maruyama, *Stochastic Problems in Population Genetics*, Lecture Notes in Biomathematics 17, Springer (1977), <https://doi.org/10.1007/978-3-642-93065-2>.
