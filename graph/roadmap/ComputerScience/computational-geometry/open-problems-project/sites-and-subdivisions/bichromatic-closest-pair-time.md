# Expected time to find a bichromatic closest pair

Fix an integer $d\ge 3$ and let $h=\lceil d/2\rceil$. Given $n\ge 1$ red points and $n$ blue points in $\mathbb{R}^d$, a randomized real RAM algorithm finds a red point $r$ and a blue point $b$ minimizing the Euclidean distance $\lVert r-b\rVert_2$ over all red-blue pairs. For each input the expected running time over the algorithm’s random choices is $O(n^{2h/(h+1)})$.

## Depends on

- [Real $n$-space with the Euclidean norm](../../../../Analysis/function-spaces/radial-sobolev-embedding/rn.md)
- [Real RAM, the Real 3SUM hypothesis and the Real APSP hypothesis](../../../../TheoryOfComputation/fine-grained-complexity/real-hypotheses-and-combinatorial-matrix-multiplication/real-ram-real-3sum-real-apsp-hypotheses.md): the real RAM definition only.
- [Las Vegas and Monte Carlo algorithms](../../../randomized-algorithms/probabilistic-analysis-tools/las-vegas-and-monte-carlo-algorithms-in-machine-models.md)

## Proof depends on

- [Testing for a red and a blue point at distance at most one](bichromatic-unit-distance-test.md)
- The randomized reduction from optimization to decision used by Chan and Zheng in the proof of Corollary 6.4(b).

## Sources

- P. K. Agarwal, H. Edelsbrunner, O. Schwarzkopf and E. Welzl, [*Euclidean Minimum Spanning Trees and Bichromatic Closest Pairs*](https://doi.org/10.1007/BF02574698), *Discrete & Computational Geometry* 6 (1991), 407–422, read in the [Springer PDF](https://link.springer.com/content/pdf/10.1007/BF02574698.pdf), §1, p. 408, for the pair to be found.
- T. M. Chan and D. W. Zheng, [*Hopcroft’s Problem, Log-Star Shaving, 2D Fractional Cascading, and Decision Trees*](https://doi.org/10.1137/1.9781611977073.10), SODA 2022, 190–210, read in [arXiv:2111.03744v2](https://arxiv.org/html/2111.03744v2), §4.3 (real RAM), §6.3, Corollary 6.4(b) and its proof.
