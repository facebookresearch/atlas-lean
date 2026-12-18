# Etheridge-Pfaffelhuber-Wakolbinger approximate sampling formula under genetic hitchhiking

At a neutral locus linked to a strongly selected sweep, the sample genealogy is approximated, with error of order $(\log\alpha)^{-2}$, by a marked Yule tree giving an explicit sampling formula.

Let $\alpha \gt 0$ be the scaled selection coefficient of a beneficial allele that sweeps to fixation in a large population, and let a neutral locus be at scaled recombination rate $\rho = r\alpha/\log\alpha$ from the selected locus, with $r \ge 0$ fixed. Consider a sample of $n$ genes taken at the end of the sweep and the partition of the sample according to the ancestral lineages at the start of the sweep.

**Theorem (Etheridge, Pfaffelhuber and Wakolbinger, 2006).** There is an explicit random partition $\Pi^{\mathrm{Yule}}_n$, defined from a Yule tree describing the beneficial lineage's ancestry with recombination marks, such that

$$
d_{\mathrm{TV}}\bigl(\mathcal L(\Pi_n), \mathcal L(\Pi^{\mathrm{Yule}}_n)\bigr) = O\bigl((\log\alpha)^{-2}\bigr) \qquad (\alpha \to \infty).
$$

The approximating formula improves the star-like approximation, whose error is of order $(\log\alpha)^{-1}$, by allowing pairs of sampled lineages to escape the sweep together.

## Depends on

- [Genealogies under a hard selective sweep](../../../detecting-selection/selective-sweeps/genealogies-under-selection/hard-selective-sweep-genealogy.md)
- [Ewens sampling formula](../../../population-genetics/allelic-diversity-and-sampling-formulas/ewens-sampling-formula-and-the-chinese-restauran/ewens-prob.md)

## Proof depends on

- [Joint escape of sampled lineages from a selective sweep](../../../detecting-selection/selective-sweeps/genealogies-under-selection/escape-from-a-sweep-by-recombination.md)
- [Hoppe's urn generates the Ewens sampling formula](../../../population-genetics/allelic-diversity-and-sampling-formulas/ewens-sampling-formula-and-the-chinese-restauran/hoppe-law-eq-ewens-prob.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. The structured coalescent in the background of a sweep and the Yule-process approximation of the beneficial lineage's genealogy.
2. Recombination escape events along the Yule tree and the coupling with the true ancestral partition.
3. Total-variation error bound of order $(\log\alpha)^{-2}$ and the explicit sampling formula.

## Sources

- [Etheridge, Pfaffelhuber and Wakolbinger, *An approximate sampling formula under genetic hitchhiking*, The Annals of Applied Probability (2006)](https://doi.org/10.1214/105051606000000114)
