# Wright–Fisher diffusion bridges

For the neutral Wright–Fisher diffusion with mutation parameters $\theta_1, \theta_2 > 0$ and transition density $f(x, y; t)$, the density at time $s$ of the bridge from $x$ at time $0$ to $z$ at time $t$ is

$$f_{z,t}(x, y; s) = \frac{f(x, y; s)\,f(y, z; t - s)}{f(x, z; t)}, \qquad 0 < s < t,$$

for $0 < x, y, z < 1$ (Jenkins and Spanò 2017, equation (11), citing Fitzsimmons, Pitman and Yor (1992) and Schraiber, Griffiths and Evans (2013)). It is a mixture of Beta$(\theta_1 + l + j,\ \theta_2 + m + k - l - j)$ densities over the indices $(m, k, l, j)$; the [Beta-mixture expansion of the neutral Wright–Fisher bridge density](beta-mixture-expansion-of-the-neutral-wright-fisher-bridge-density.md) gives the formula and its weights (Jenkins and Spanò, Proposition 2 and equation (13)).

The weights form a probability mass function on $\mathbb N^4$. Drawing $(M, K, L, J)$ from them and then $Y$ from the corresponding Beta law gives exact samples from the bridge (Algorithm 4). For a nonneutral drift that satisfies the conditions (WF1)–(WF4) stated in [exact simulation of the Wright–Fisher diffusion with selection](exact-simulation-with-selection/exact-skeletons-by-retrospective-rejection.md), the bridge is simulated by rejection with the neutral bridge as candidate (Section 6). Condition (WF1) asks for absolute continuity; rejection cannot produce a target law that is singular with respect to the candidate.

## Depends on

- [Exact sampling of neutral Wright–Fisher marginals with mutation](exact-simulation-of-the-wright-fisher-diffusion.md)
- [Jacobi series of the Wright–Fisher transition density with mutation](jacobi-series-of-the-mutation-transition-density.md)
- [Beta-mixture marginals for every mutation Wright-Fisher solution](line-of-descent-mixture-representation-of-the-tr.md)
- [Finite and entrance transition probabilities for the mutation line-count process](transition-probabilities-q-theta-n-t-of-the-non.md)
- [Beta-mixture expansion of the neutral Wright–Fisher bridge density](beta-mixture-expansion-of-the-neutral-wright-fisher-bridge-density.md)
- [Exact simulation of the Wright–Fisher diffusion with selection](exact-simulation-with-selection/exact-skeletons-by-retrospective-rejection.md)
- [Beta density integrates to one](../../../../../Probability/distributions/continuous/beta-laws-and-order-statistics/beta-distribution/integral-beta-pdfreal.md)

## Proof depends on

- [Beta-mixture expansion of the neutral Wright–Fisher bridge density](beta-mixture-expansion-of-the-neutral-wright-fisher-bridge-density.md)
- [Beta-mixture marginals for every mutation Wright-Fisher solution](line-of-descent-mixture-representation-of-the-tr.md)
- [Alternating-series bounds for the line-of-descent probabilities](alternating-series-bounds-for-q-n-t.md)

## Expansion

1. Prove that the kernel formula gives the law at time $s$ of the bridge for interior endpoints (stated without proof in Jenkins and Spanò, Section 3.1, equation (11)).
2. Prove, as a separate statement, that the bridge is a Markov process (stated without proof in Jenkins and Spanò, Section 3.1).
3. Prove that, for drifts satisfying (WF1)–(WF4), the rejection simulation of nonneutral bridges with the neutral bridge as candidate is exact (stated without proof in Jenkins and Spanò, Section 6).
4. Exact sampling from the four-index weights with finitely many evaluated terms.
5. For $\theta_1,\theta_2>0$, define bridges ending at $0$ or $1$ by a justified limit. Treat ordinary conditioning separately, in regimes where the endpoint has positive probability.

## Sources

- P. A. Jenkins and D. Spanò, Exact simulation of the Wright–Fisher diffusion, Ann. Appl. Probab. 27 (2017), 1478–1509, Section 2, Section 3.1, equations (11)–(13), Proposition 2, Algorithm 4 and Section 6. <https://doi.org/10.1214/16-AAP1236> <https://arxiv.org/abs/1506.06998>
