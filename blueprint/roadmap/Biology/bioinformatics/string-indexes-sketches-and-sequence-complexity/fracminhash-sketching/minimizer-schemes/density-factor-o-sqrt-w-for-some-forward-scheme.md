# Density factor O(sqrt w) for some forward scheme

This page asks how slowly the density factor of a forward scheme can grow when the $k$-mer length $k$ stays fixed and the window size $w$ grows. Forward schemes are more general than minimizers schemes.

Use the definitions of local schemes and density from [Universal sets and asymptotically optimal minimizer density](universal-sets-and-asymptotically-optimal-minimizer-density.md). $\Sigma$ is an alphabet of size $\sigma$, and a window is a string of $w$ consecutive $k$-mers, so it has $w+k-1$ characters. A local scheme $f$ is a function that selects one $k$-mer in each window, that is $f : \Sigma^{w+k-1} \to [0 : w-1]$. A forward scheme is a local scheme whose selected positions are non-decreasing along the sequence. $d_{f,k,w}$ is the density of $f$. This is the expected proportion of selected positions on an infinitely long sequence whose characters are IID. The density factor is $d_{f,k,w}\,(w+1)$, which is the average number of selected $k$-mers per window of $w+1$ $k$-mers.

**Proposition.** For fixed $k$ and as $w \to \infty$, there exist **forward schemes** (local schemes whose selected positions are non-decreasing along the sequence) with density factor $O(\sqrt{w})$.

## Depends on

- [Universal sets and asymptotically optimal minimizer density](universal-sets-and-asymptotically-optimal-minimizer-density.md)

## Proof depends on

None.

## Expansion

The $O(\sqrt{w})$ forward scheme applies a minimizers order on shorter $k'$-mers with $k' = \log_\sigma \sqrt{w}$, which still selects positions inside each window.

## Sources

- G. Marçais, D. DeBlasio, C. Kingsford, "Asymptotically optimal minimizers schemes", Bioinformatics 34(13) (2018) i13–i22, Proposition 7 (Section 3.2), <https://doi.org/10.1093/bioinformatics/bty258>, PMCID PMC6037127.
