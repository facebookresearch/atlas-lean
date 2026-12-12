# Myers and Griffiths's haplotype and history bounds on the minimum number of recombination events

Any ancestral history of a sample without recurrent mutation needs at least $H - S - 1$ recombinations to explain $H$ distinct haplotypes at $S$ segregating sites.

Consider a sample of binary sequences evolving under the infinite-sites model (each site mutates at most once) with recombination, and fix an interval of sites containing $S$ segregating sites on which the sample has $H$ distinct haplotypes. Let $R_{\min}$ be the minimum number of recombination events over all ancestral histories (ancestral recombination graphs) explaining the sample.

**Theorem (Myers and Griffiths, 2003).** Every such history contains at least $H - S - 1$ recombination events affecting the interval, so

$$
R_{\min} \ge H - S - 1.
$$

Local bounds of this kind on overlapping intervals combine by dynamic programming into a global lower bound on $R_{\min}$ for the whole sequence, which is always at least the Hudson-Kaplan bound obtained from the four-gamete test.

## Depends on

- [Hudson and Kaplan's $R_m$](../../hudson-kaplan-bound-on-recombination-events/rm.md)
- [Four-gamete condition for two sites](../../hudson-kaplan-bound-on-recombination-events/four-gametes.md)

## Proof depends on

- [A valid breakpoint set is at least as large as any disjoint family of four-gamete intervals](../../hudson-kaplan-bound-on-recombination-events/card-le-card-of-is-breakpoint-set.md)
- [Characterization of site pairs failing the four-gamete test](../../hudson-kaplan-bound-on-recombination-events/not-four-gametes-iff.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Ancestral histories with coalescence, mutation and recombination events and the minimum number of recombinations.
2. Counting argument: going back in time, each mutation can remove at most one haplotype and each coalescence merges lineages, so recombinations must create the excess haplotypes.
3. Combination of local bounds over intervals and comparison with the four-gamete bound.

## Sources

- [Myers and Griffiths, *Bounds on the Minimum Number of Recombination Events in a Sample History*, Genetics (2003)](https://doi.org/10.1093/genetics/163.1.375)
