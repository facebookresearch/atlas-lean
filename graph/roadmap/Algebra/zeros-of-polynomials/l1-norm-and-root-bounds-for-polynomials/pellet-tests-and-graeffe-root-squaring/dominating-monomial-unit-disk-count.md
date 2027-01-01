# A dominating monomial determines the root count in the unit disk

Let $G\in\mathbb C[X]$ be nonzero, let $b\in\mathbb C$, and let $k\in\mathbb Z$ with $k\ge0$. Suppose that for every $w\in\mathbb C$ with $|w|=1$,

$$
|G(w)-bw^k|<|bw^k|.
$$

Then the sum of the multiplicities of the distinct roots of $G$ in the open unit disk $\{w\in\mathbb C:|w|<1\}$ is $k$. A disk containing no roots has count zero.

## Depends on

- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md)

## Proof depends on

- [Rouché's theorem on a disc](../../../../Analysis/complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/rouch-s-theorem/rouche-closed-ball.md)
- [Sum root Multiplicity eq nat Degree](../../../../Analysis/complex-analysis/cauchy-theory/meromorphic-functions-on-the-riemann-sphere/sum-root-multiplicity-eq-nat-degree.md)

## Remarks

The inequality at $w=1$ forces $b\ne0$. Apply Rouché's theorem to $bX^k$ and the perturbation $G-bX^k$, both holomorphic on a neighborhood of the closed unit disk. The monomial has degree $k$, and any root it has is at zero, so its full multiplicity count lies in the open unit disk. For $k=0$ it is a nonzero constant, and the count is zero.

This is a Rouché-based proof lemma for Theorem 1 of the cited arXiv preprint; the preprint states the Pellet count, not this boundary-inequality formulation.

## Sources

- R. Becker, M. Sagraloff, V. Sharma and C. Yap, [*A near-optimal subdivision algorithm for complex root isolation based on the Pellet test and Newton iteration*](https://arxiv.org/pdf/1509.06231v4), arXiv:1509.06231v4 (2016), §1.1, p. 4, for the dominant-coefficient criterion; §3.1, Theorem 1 and its preceding unit-disk equivalence, p. 13, for the root count this lemma supports.
