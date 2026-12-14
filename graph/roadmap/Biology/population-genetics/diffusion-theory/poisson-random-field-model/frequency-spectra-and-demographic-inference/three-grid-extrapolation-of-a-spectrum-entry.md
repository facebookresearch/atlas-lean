# Three-grid quadratic extrapolation of a spectrum entry

Let $\Delta_1, \Delta_2, \Delta_3 > 0$ be three distinct grid sizes, the frequency of the first grid point of a numerical solution of the [multi-population diffusion](../multipopulation-diffusion-with-migration-and-admixture.md), and let $M_1, M_2, M_3 > 0$ be the values of one entry of the [expected joint frequency spectrum](../expected-joint-allele-frequency-spectrum-and-poisson-likelihood.md) computed on these grids. There are unique real numbers $c$, $a$ and $b$ with

$$\log M_i = c + a\Delta_i + b\Delta_i^2 \qquad (i = 1, 2, 3),$$

since the three $\Delta_i$ are distinct, and the **extrapolated entry** is $M_\infty = e^c$, the value at $\Delta = 0$ of the fitted model.

## Remarks

The source's claims beyond the statement above. From Methods, Numerics: "the minimum frequency in our numerical simulation is that of the first grid point, denoted $\Delta$. To overcome this, we extrapolate our results to an infinitely fine grid." After Equation (5): "This vastly increases both the speed and accuracy of our calculation (Supplementary Figure 3 in Text S1). While higher-order extrapolations may improve accuracy in some cases, they may also be more sensitive to numerical noise." Text S1, §2.4: "we use Richardson extrapolation [1], extrapolating on the log of each entry of the AFS, as in Eqn. 5."

## Related topics

- [Finite-difference scheme for the multi-population diffusion in dadi](finite-difference-scheme-for-the-multi-population-diffusion.md): the numerical solution of the diffusion on a nonuniform grid that computes the entries $M_i$, a node still to break down.

## Depends on

- [Expected joint allele-frequency spectrum and its Poisson likelihood](../expected-joint-allele-frequency-spectrum-and-poisson-likelihood.md)
- [Multi-population diffusion for the joint allele-frequency density](../multipopulation-diffusion-with-migration-and-admixture.md)

## Proof depends on

None.

## Sources

- R. N. Gutenkunst, R. D. Hernandez, S. H. Williamson and C. D. Bustamante, Inferring the joint demographic history of multiple populations from multidimensional SNP frequency data, PLoS Genet. 5 (2009), e1000695, Methods (Numerics; Equation 5): $\log M_{\mathrm{calc}}(\Delta) = \log M_\infty + a\Delta + b\Delta^2$, solved for $M_\infty$ from three evaluations at different grid sizes $\Delta$. <https://doi.org/10.1371/journal.pgen.1000695>
