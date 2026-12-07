# k-mer completeness

This page defines a reference-free measure of how much of an individual's genome a genome assembly contains. The measure compares the $k$-mers of the assembly with the $k$-mers of high-accuracy reads from the same individual, after it removes read $k$-mers that are likely sequencing errors.

**Setting.** Fix an integer $k \ge 1$. Let $\mathcal{A}$ be the multiset of $k$-mers of a genome assembly (one for each window of $k$ consecutive bases in a sequence of the assembly), and let $\mathcal{R}$ be the set of $k$-mers present in high-accuracy reads of the same individual. The multiplicity of a read $k$-mer is the number of times it occurs in the reads. The $k$-mer count histogram gives, for each multiplicity $x$, the number of read $k$-mers with multiplicity $x$, and its slope at $x$ is the change in that number from one multiplicity to the next.

**Definition.** Call a read $k$-mer reliable if its multiplicity in the reads is at least a threshold $x^*$, the first multiplicity at which the $k$-mer count histogram has positive slope (separating the error peak from the genomic peak), assumed to exist. The $k$-mer completeness is the fraction of reliable read $k$-mers that occur in the assembly; it is defined when at least one read $k$-mer is reliable.

## Expansion

With parental reads, the same set operations on inherited haplotype-specific $k$-mers ("hap-mers") give haplotype completeness.

## Sources

- A. Rhie, B. P. Walenz, S. Koren and A. M. Phillippy, "Merqury: reference-free quality, completeness, and phasing assessment for genome assemblies", Genome Biology 21 (2020), 245, Methods ("K-mer completeness"), <https://doi.org/10.1186/s13059-020-02134-9>, PMCID PMC7488777.
