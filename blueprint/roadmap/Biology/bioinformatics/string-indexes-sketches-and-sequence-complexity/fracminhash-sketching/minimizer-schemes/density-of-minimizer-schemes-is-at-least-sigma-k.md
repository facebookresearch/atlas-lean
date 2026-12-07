# Density of minimizer schemes is at least sigma^-k

This page asks whether the density of a minimizers scheme can become arbitrarily small. It gives a lower bound that holds for every window size $w$ and depends only on the alphabet size and $k$.

Use the definitions of local schemes, minimizers schemes and density from [Universal sets and asymptotically optimal minimizer density](universal-sets-and-asymptotically-optimal-minimizer-density.md). $\Sigma$ is an alphabet of size $\sigma$, and a window is a string of $w$ consecutive $k$-mers. A minimizers scheme $f$ is given by a total order on $\Sigma^k$. In each window it selects the left-most position of the smallest $k$-mer. $d_{f,k,w}$ is its density for windows of $w$ consecutive $k$-mers. This is the expected proportion of selected positions on an infinitely long sequence whose characters are IID.

**Proposition.** For any minimizers scheme $f$, $d_{f,k,w} \ge \sigma^{-k}$ for all $w$.

## Depends on

- [Universal sets and asymptotically optimal minimizer density](universal-sets-and-asymptotically-optimal-minimizer-density.md)

## Proof depends on

None.

## Expansion

Floor: the globally smallest $k$-mer $\mu$ is selected at every occurrence, and in a de Bruijn sequence of order $w+k$ it occurs $\sigma^w$ times among $\sigma^{w+k}$ positions.

## Sources

- G. Marçais, D. DeBlasio, C. Kingsford, "Asymptotically optimal minimizers schemes", Bioinformatics 34(13) (2018) i13–i22, Proposition 6 (Section 3.2), <https://doi.org/10.1093/bioinformatics/bty258>, PMCID PMC6037127.
