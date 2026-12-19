# Distinct chromosomes in discovery reads sampled with replacement

**Lemma (Nielsen, Hubisz and Clark, Theory and Methods, Case 2, Equation 6).** Draw $a\ge 1$ times independently and uniformly from a panel of $m\ge 1$ labeled chromosomes, with replacement. Let $D$ count the distinct chromosomes drawn, and let $S(a,d)$ be the Stirling number of the second kind, which counts partitions of the $a$ draw positions into $d$ nonempty blocks. For $1\le d\le\min(a,m)$,

$$\Pr(D=d)=\frac{\binom{m}{d}d!S(a,d)}{m^a}.$$

An ordered draw sequence with $d$ distinct chromosomes is specified by the chosen chromosomes, the partition of positions by chromosome, and the assignment of chromosome labels to the blocks. This law supplies the distinct-depth weights for [ascertainment with unrecorded depth](ascertainment-probability-unrecorded-depth.md) when the read count is given but chromosome identities are not.

## Sources

- R. Nielsen, M. J. Hubisz and A. G. Clark, *Reconstituting the frequency spectrum of ascertained single-nucleotide polymorphism data*, Genetics 168 (2004), 2373–2382, Theory and Methods, Case 2, Equation 6 and its accompanying counting argument. <https://doi.org/10.1534/genetics.104.031039>
