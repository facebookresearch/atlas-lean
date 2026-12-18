# Normalized marked jump rule for two-site Hudson simulation

Run Hudson’s segment algorithm at sites $0$ and $1$ in a constant-size population. In time $s$, with $k$ extant ancestors and $L$ available links, common-ancestor events occur at total rate $k(k-1)$ and choose an unordered pair of distinct ancestors uniformly, while recombination events occur at total rate $\rho L$ and choose an available link uniformly, where $\rho\geq0$ is the scaled recombination rate. Set $t=2s$. Retain the carried sites of each extant ancestor, keeping different ancestors distinct even when they carry the same sites. In time $t$, each ancestor carrying both sites has a split at rate $\rho/2$ into one ancestor carrying site $0$ only and one ancestor carrying site $1$ only, and no single-site ancestor can split. Each unordered pair of distinct ancestors merges at rate $1$. The merger replaces the pair by an ancestor carrying the union of their sites and records a coalescence at each site carried by both. A coalescing site is discarded if no third ancestor carries it, and an ancestor with no remaining material is omitted.

## Depends on

- [Coalescent with recombination: ancestral-material state space and generator](../coalescent-with-recombination-ancestral-material.md)
- [msprime's segment representation of Hudson's algorithm](msprime-algorithm-refinement.md)
- [Available recombination links at two sites](hudson-two-site-available-links.md)

## Proof depends on

- [Each ancestor carrying both sites contributes one available link](hudson-two-site-link-count.md)

## Sources

- J. Kelleher, A. M. Etheridge and G. McVean, "Efficient Coalescent Simulation and Genealogical Analysis for Large Sample Sizes", PLOS Computational Biology 12(5):e1004842 (2016), doi:10.1371/journal.pcbi.1004842, Methods, Efficient coalescent simulation, “Hudson’s algorithm with sparse trees,” pp. 5–6 (event rates, breakpoint split, merger, and removal of completed material).
