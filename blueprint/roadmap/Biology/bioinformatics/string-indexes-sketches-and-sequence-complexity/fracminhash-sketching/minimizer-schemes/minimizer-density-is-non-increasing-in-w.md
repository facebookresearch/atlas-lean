# Minimizer density is non-increasing in w

This page asks how the density of a minimizers scheme changes when the $k$-mer length $k$ stays fixed and the window size $w$ grows.

Use the definitions of local schemes, minimizers schemes and density from [Universal sets and asymptotically optimal minimizer density](universal-sets-and-asymptotically-optimal-minimizer-density.md). $\Sigma$ is an alphabet of size $\sigma$, and a window is a string of $w$ consecutive $k$-mers, so it has $w+k-1$ characters. A minimizers scheme $f$ is given by a total order on $\Sigma^k$. In each window it selects the left-most position of the smallest $k$-mer. $d_{f,k,w}$ is its density for windows of $w$ consecutive $k$-mers. This is the expected proportion of selected positions on an infinitely long sequence whose characters are IID.

**Proposition.** For any minimizers scheme $f$ and fixed $k$, the map $w \mapsto d_{f,k,w}$ is non-increasing.

## Depends on

- [Universal sets and asymptotically optimal minimizer density](universal-sets-and-asymptotically-optimal-minimizer-density.md)

## Proof depends on

None.

## Expansion

Monotonicity: on a de Bruijn sequence of order $w+k+1$, if the window of $w+1$ $k$-mers starting at $i$ selects a different $k$-mer than the window of $w$ $k$-mers starting at $i$, the new right-most $k$-mer at $i+w$ is smaller than all others, so it is also selected by the $w$-window starting at $i+1$; hence the selected set for $w+1$ is contained in that for $w$.

## Sources

- G. Marçais, D. DeBlasio, C. Kingsford, "Asymptotically optimal minimizers schemes", Bioinformatics 34(13) (2018) i13–i22, Proposition 5 (Section 3.2), <https://doi.org/10.1093/bioinformatics/bty258>, PMCID PMC6037127.
