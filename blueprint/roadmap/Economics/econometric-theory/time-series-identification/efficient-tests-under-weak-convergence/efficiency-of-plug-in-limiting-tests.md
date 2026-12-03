# Efficient limiting tests are asymptotically efficient among tests valid under the weak convergence assumption

In the setting of [tests under a weak convergence assumption](testing-under-a-weak-convergence-assumption.md), let $\varphi^*_S : S \to [0, 1]$ be a level-$\alpha$ test in the limiting problem that maximizes weighted average power $\mathrm{WAP}$ subject to (5) and (6), suppose $\varphi^*_S$ is continuous at $\mu_P$-almost every point, and put $\hat\varphi^*_T = \varphi^*_S \circ h_T$.

**Theorem.**

1. $\hat\varphi^*_T$ satisfies (8), (10) and (11), and

    $$
    \lim_{T} \mathrm{WAP}_T(\hat\varphi^*_T, m) = \mathrm{WAP}(\varphi^*_S)
    $$

    for every $m \in \mathcal M$.

2. For every test $\varphi_T$ satisfying (8), (10) and (11),

    $$
    \limsup_{T} \mathrm{WAP}_T(\varphi_T, m) \le \mathrm{WAP}(\varphi^*_S)
    $$

    for every $m \in \mathcal M$.

So a test that beats $\hat\varphi^*_T$ in asymptotic weighted average power under some model with $X_T \to P(\theta)$ weakly must over-reject asymptotically under another such model.

Part 1 is [proved on its own page](plug-in-limiting-tests-keep-their-limiting-properties.md) for any limiting test of level $\alpha$ satisfying (5) and (6).

## Depends on

- [Tests under a weak convergence assumption](testing-under-a-weak-convergence-assumption.md)
- [A plug-in test based on an almost everywhere continuous limiting test keeps its limiting properties](plug-in-limiting-tests-keep-their-limiting-properties.md)

## Proof depends on

- [Neyman–Pearson lemma](../../../../Probability/hypothesis-testing/neyman-pearson-dominated-two-simple.md)

## Sources

- U. K. Müller, "Efficient tests under a weak convergence assumption", *Econometrica* 79(2):395–435, 2011, <https://doi.org/10.3982/ECTA7793>: Section 2.4, Theorem 1 and the heuristic proof that follows it; Appendix, proof of Theorem 1.
