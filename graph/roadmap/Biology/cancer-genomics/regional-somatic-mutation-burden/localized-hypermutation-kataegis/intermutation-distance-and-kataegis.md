# Intermutation distance

Let the somatic substitutions of a genome be listed in genomic order at positions $p_1 < p_2 < \dots < p_n$ within a chromosome. The intermutation distance of the $i$-th substitution is

$$d_i = p_i - p_{i-1}, \qquad i \ge 2,$$

the distance to the substitution immediately before it. The same difference is defined for any sequence of positions in a type with subtraction; in the natural numbers the subtraction is truncated, which changes nothing for increasing positions. A rainfall plot displays $\log_{10} d_i$ against $p_i$, coloured by substitution class (the [rainfall-plot point](../rainfall-point.md)); runs of many consecutive small $d_i$ are the signature of localized hypermutation (kataegis), and the laws of the distances under uniform mutation have pages of their own, such as [the independent geometric distances of the Bernoulli model](../i-indep-fun-intermutation-distance.md) and [the interarrival times of a Poisson process](../intermutation-distance-poisson-mutation.md).

## Sources

- Nik-Zainal S, Alexandrov LB, Wedge DC, et al. Mutational processes molding the genomes of 21 breast cancers. *Cell* 149:979-993 (2012), "kataegis" and Figures 3 and S2. DOI <https://doi.org/10.1016/j.cell.2012.04.024>. PMCID PMC3414841.
