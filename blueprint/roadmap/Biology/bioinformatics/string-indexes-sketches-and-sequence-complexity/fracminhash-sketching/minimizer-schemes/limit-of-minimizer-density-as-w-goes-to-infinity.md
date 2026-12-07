# Limit of minimizer density as w goes to infinity

This page asks what happens to the density of a minimizers scheme when the $k$-mer length $k$ stays fixed and the window size $w$ grows without bound.

Use the definitions of local schemes, minimizers schemes and density from [Universal sets and asymptotically optimal minimizer density](universal-sets-and-asymptotically-optimal-minimizer-density.md). $\Sigma$ is an alphabet of size $\sigma$, and a window is a string of $w$ consecutive $k$-mers. A minimizers scheme $f$ is given by a total order on $\Sigma^k$. In each window it selects the left-most position of the smallest $k$-mer. $d_{f,k,w}$ is its density for windows of $w$ consecutive $k$-mers. This is the expected proportion of selected positions on an infinitely long sequence whose characters are IID.

**Theorem.** For any minimizers scheme $f$ and fixed $k$,

$$\lim_{w \to \infty} d_{f,k,w} = \sigma^{-k}.$$

## Depends on

- [Universal sets and asymptotically optimal minimizer density](universal-sets-and-asymptotically-optimal-minimizer-density.md)

## Proof depends on

- [Density of minimizer schemes is at least sigma^-k](density-of-minimizer-schemes-is-at-least-sigma-k.md)

## Expansion

Limit: when $w \gg \sigma^k$ almost every window contains the globally smallest $k$-mer $\mu$, so almost every selected position is an occurrence of $\mu$; the order on the remaining $k$-mers becomes irrelevant.

## Sources

- G. Marçais, D. DeBlasio, C. Kingsford, "Asymptotically optimal minimizers schemes", Bioinformatics 34(13) (2018) i13–i22, Theorem 2 (Sections 2.2.2 and 3.2), <https://doi.org/10.1093/bioinformatics/bty258>, PMCID PMC6037127.
