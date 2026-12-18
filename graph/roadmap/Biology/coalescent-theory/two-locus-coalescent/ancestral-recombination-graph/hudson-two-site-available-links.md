# Available recombination links at two sites

Consider a Hudson ancestral-material state at sites $0$ and $1$. Let $P$ be the finite set of extant ancestors, each represented by a nonempty collection of pairwise disjoint segments with half-open intervals $[\ell,r)$ and integer endpoints $0\leq\ell<r\leq2$. An ancestor carries a site if one of its intervals contains that site. Define the set of available recombination links to consist of pairs $(a,b)$ where $a\in P$ and $b$ is an integer strictly between the smallest left endpoint and the largest right endpoint of the intervals of $a$. Write $L$ for the cardinality of this set.

## Depends on

- [Coalescent with recombination: ancestral-material state space and generator](../coalescent-with-recombination-ancestral-material.md)
- [msprime's segment representation of Hudson's algorithm](msprime-algorithm-refinement.md)

## Proof depends on

None.

## Sources

- J. Kelleher, A. M. Etheridge and G. McVean, "Efficient Coalescent Simulation and Genealogical Analysis for Large Sample Sizes", PLOS Computational Biology 12(5):e1004842 (2016), doi:10.1371/journal.pcbi.1004842, Methods, Efficient coalescent simulation, “Hudson’s algorithm with sparse trees,” p. 5 (available-link formula).
