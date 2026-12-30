# Probability of repeated mutation at one site on a fixed genealogy

Fix one site in a finite sequence and a finite rooted genealogy $T$ for that site. The branches have nonnegative lengths, and all leaves are the same distance from the root. Let $L$ be the sum of the branch lengths. For $\theta > 0$, suppose mutations at this site form a Poisson point process on $T$ with rate $\theta/2$ per unit branch length. Let $H$ count all mutation events at the site, not the distinct alleles observed at the leaves.

With $T$ fixed, $H$ has the Poisson law with mean $\lambda = \theta L/2$. The probability of repeated mutation, without conditioning on a first mutation, is

$$
\Pr(H \ge 2) = 1 - e^{-\lambda} - \lambda e^{-\lambda}.
$$

## Depends on

- [Poisson point process with finite intensity](../../../Probability/point-processes/poisson-point-processes/poisson-point-process.md)

## Proof depends on

- [Point counts of a Poisson point process are Poisson](../../../Probability/point-processes/poisson-point-processes/map-apply-eq-poisson-measure.md)
- [Upper tail of a Poisson law](../../../Probability/distributions/continuous/gamma-and-chi-square-laws/poisson-gamma-duality/poisson-measure-real-ici.md)

## Sources

- J. Wakeley, W.-T. Fan, E. Koch and S. Sunyaev, *Recurrent mutation in the ancestry of a rare variant*, Genetics 224 (2023), iyad049, Appendix, Theorem A2, setup and first sentence of the proof (PMC10324944, version 1): the fixed-tree model and the law of the total count.
- K. E. Johnson, C. J. Adams and B. F. Voight, *Identifying rare variants inconsistent with identity-by-descent in population-scale whole-genome sequencing data*, Methods in Ecology and Evolution 13 (2022), 2429–2442, §5.7, equation (14) (author manuscript NIHMS2002763): the formula for $\Pr(H \ge 2)$ in terms of the Poisson mean. The authors use a context-specific polymorphism probability for $\lambda$.
