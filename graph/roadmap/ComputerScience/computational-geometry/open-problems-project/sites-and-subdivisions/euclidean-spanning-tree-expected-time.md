# Expected time to construct a Euclidean minimum spanning tree

For each fixed integer $d\ge 3$, put $h=\lceil d/2\rceil$. There is a randomized real RAM algorithm that constructs a Euclidean minimum spanning tree of any set of $n\ge 1$ points in $\mathbb{R}^d$. Its expected running time on each input, with expectation over the algorithm’s random choices, is

$$
O\left(n^{2h/(h+1)}\right).
$$

## Depends on

- [Euclidean minimum spanning tree of a point set](euclidean-minimum-spanning-tree.md)
- [Real RAM, the Real 3SUM hypothesis and the Real APSP hypothesis](../../../../TheoryOfComputation/fine-grained-complexity/real-hypotheses-and-combinatorial-matrix-multiplication/real-ram-real-3sum-real-apsp-hypotheses.md): the real RAM definition only.
- [Las Vegas and Monte Carlo algorithms](../../../randomized-algorithms/probabilistic-analysis-tools/las-vegas-and-monte-carlo-algorithms-in-machine-models.md)

## Proof depends on

- [Expected time to find a bichromatic closest pair](bichromatic-closest-pair-time.md)
- The reduction from tree construction to bichromatic closest pairs (Agarwal, Edelsbrunner, Schwarzkopf and Welzl, Springer PDF, §4, Theorem 5; Chan and Zheng, proof of Corollary 6.4(c)).

## Sources

- T. M. Chan and D. W. Zheng, [*Hopcroft’s Problem, Log-Star Shaving, 2D Fractional Cascading, and Decision Trees*](https://doi.org/10.1137/1.9781611977073.10), SODA 2022, 190–210, read in [arXiv:2111.03744v2](https://arxiv.org/html/2111.03744v2), §4.3 (real RAM), §6.3, Corollary 6.4(c) and its proof.
- P. K. Agarwal, H. Edelsbrunner, O. Schwarzkopf and E. Welzl, [*Euclidean Minimum Spanning Trees and Bichromatic Closest Pairs*](https://doi.org/10.1007/BF02574698), *Discrete & Computational Geometry* 6 (1991), 407–422, read in the [Springer PDF](https://link.springer.com/content/pdf/10.1007/BF02574698.pdf), §4, pp. 412–414, especially Theorem 5.
