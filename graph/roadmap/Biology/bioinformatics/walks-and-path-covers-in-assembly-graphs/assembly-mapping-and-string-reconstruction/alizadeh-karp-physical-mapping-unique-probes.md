# Alizadeh-Karp-Weisser-Zweig physical mapping with unique probes

Ordering unique probes along a chromosome from clone hybridization data with errors amounts to a Hamming-distance traveling salesman problem: the total number of blocks of positive hybridizations is half the length of a Hamming path, and minimizing it is NP-hard.

Let $A=(a_{ij})$ be an $r\times m$ $0/1$ matrix whose rows are clones and columns are unique probes, $a_{ij}=1$ meaning probe $j$ hybridizes to clone $i$. For an ordering $\pi$ of the columns, let $\mathrm{blocks}(\pi)$ be the total number of maximal runs of ones over all rows, and append an all-zero column $z$ at both ends.

**Theorem (Alizadeh–Karp–Weisser–Zweig, 1995).** Under the hypotheses above, with $h$ the Hamming distance between columns, every ordering satisfies the identity below; consequently minimizing the number of blocks, which equals the number $r_+$ of nonzero rows exactly when the ordering has the consecutive ones property, is a Hamming traveling salesman path problem, and it is NP-hard:

$$
2\,\mathrm{blocks}(\pi)=h(z,A_{\pi(1)})+\sum_{j=1}^{m-1}h\big(A_{\pi(j)},A_{\pi(j+1)}\big)+h(A_{\pi(m)},z).
$$

Each run of ones in a row contributes exactly two changes between consecutive columns when the row is padded with zeros, which gives the identity; the paper analyzes error models and traveling-salesman-based heuristics for probe ordering.

## Depends on

- [The consecutive ones property](../../../../TheoryOfComputation/np-completeness/graph-coloring-and-partitioning/consecutive-ones-matrix-augmentation/has-consecutive-ones.md)

## Proof depends on

- [The consecutive ones property](../../../../TheoryOfComputation/np-completeness/graph-coloring-and-partitioning/consecutive-ones-matrix-augmentation/has-consecutive-ones.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Clone-probe incidence matrix and the consecutive-ones ideal.
2. Error model and the Hamming/TSP formulation of probe ordering.
3. NP-hardness and approximation/consistency results.

## Sources

- [F. Alizadeh, R. M. Karp, D. K. Weisser and G. Zweig, *Physical Mapping of Chromosomes Using Unique Probes*, Journal of Computational Biology (1995)](https://doi.org/10.1089/cmb.1995.2.159)
