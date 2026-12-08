# Where Hamming-1 neighbouring odd k-mers differ

This page concerns pairs of DNA $k$-mers of odd length that differ at exactly one position. It asks which part of the $k$-mer, or of its reverse complement, must contain the difference.

A $k$-mer is a string of $k$ bases over $\{A, C, G, T\}$. For odd $k = 2\ell + 1$, a $k$-mer splits into its $\ell$-prefix (its first $\ell$ bases), its middle base (base number $\ell + 1$) and its $\ell$-suffix (its last $\ell$ bases). The reverse complement of a $k$-mer is obtained by reversing it and replacing $A$ by $T$, $T$ by $A$, $C$ by $G$ and $G$ by $C$. The Hamming distance of two $k$-mers is the number of positions at which they carry different bases.

**Lemma (Hamming-1 neighbours).** For $k = 2\ell + 1$, two $k$-mers at Hamming distance $1$ differ in their $\ell$-suffix, in the $\ell$-suffix of their reverse complements, or in their middle base.

## Depends on

None.

## Proof depends on

None.

## Sources

- J. Zentgraf and S. Rahmann, "Fast lightweight accurate xenograft sorting", Algorithms for Molecular Biology 16 (2021), 2, Methods, "Annotating weak k-mers", Observation 1, <https://doi.org/10.1186/s13015-021-00181-w>, PMCID: PMC8017614.
