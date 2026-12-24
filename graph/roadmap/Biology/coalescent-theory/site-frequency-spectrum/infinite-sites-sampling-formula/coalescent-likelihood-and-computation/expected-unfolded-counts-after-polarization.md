# Expected unfolded counts after polarization

Sample $n \ge 2$ gene copies at a locus. Let $\xi_i$ count the segregating sites with $i$ derived copies and assume these counts have finite means. Given the true sample, apply the [misorientation model](misorientation-model.md) with the same error probability $\varepsilon \in [0,1]$ at each site. If $\xi^{\mathrm{obs}}_i$ counts the sites recorded with $i$ derived copies, then

$$\mathbb E[\xi^{\mathrm{obs}}_i] = (1-\varepsilon)\,\mathbb E[\xi_i] + \varepsilon\,\mathbb E[\xi_{n-i}], \qquad 1 \le i < n.$$

## Remarks

The source's claims beyond the statement above. Tataru et al. point out that both polarization errors and beneficial mutations can make common derived alleles more frequent in the data (Results and Discussion, Impact of ancestral error on inference, paragraph comparing the two effects after Figure 5).

## Depends on

- [Misorientation of a segregating site](misorientation-model.md)

## Sources

- K. Zeng, B. C. Jackson and H. J. Barton, *Methods for Estimating Demography and Detecting Between-Locus Differences in the Effective Population Size and Mutation Rate*, Molecular Biology and Evolution 36 (2019), 423–433, Dealing with Polarization Errors, Eq. (1), at a single locus. <https://pmc.ncbi.nlm.nih.gov/articles/PMC6409433/#E1>
- P. Tataru, M. Mollion, S. Glémin and T. Bataillon, *Inference of Distribution of Fitness Effects and Proportion of Adaptive Substitutions from Polymorphism Data*, Genetics 207 (2017), 1103–1119, Method, Eq. (7) (per-site means, with the distortion factors set to one), and Results and Discussion, Impact of ancestral error on inference, third paragraph. <https://pmc.ncbi.nlm.nih.gov/articles/PMC5676230/>
