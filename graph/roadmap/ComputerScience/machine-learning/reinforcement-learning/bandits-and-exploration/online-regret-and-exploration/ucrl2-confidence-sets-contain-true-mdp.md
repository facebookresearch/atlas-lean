# UCRL2 confidence sets contain the true MDP with high probability

At every step $t \ge 1$, the probability that the true MDP lies outside the set of MDPs that UCRL2 considers plausible at step $t$ is less than $\delta/(15t^6)$. Summed over $t$, this bounds the regret contributed by episodes whose confidence set fails.

Let $M$ be an MDP with $S$ states, $A$ actions, rewards drawn independently from distributions on $[0, 1]$ with means $\bar r(s, a)$, and transition laws $p(\cdot \mid s, a)$, and let $\delta \in (0, 1)$. For $t \ge 1$ let $\mathcal{M}(t)$ be the set of plausible MDPs that [UCRL2](ucrl2-and-extended-value-iteration.md) forms from the observations before step $t$: rewards $\tilde r(s, a) \in [0, 1]$ and transition laws $\tilde p(\cdot \mid s, a)$ with

$$
|\tilde r(s, a) - \hat r(s, a)| \le \sqrt{\frac{7\log(2SAt/\delta)}{2\max\{1, N(s, a)\}}}, \qquad \big\lVert \tilde p(\cdot \mid s, a) - \hat p(\cdot \mid s, a)\big\rVert_1 \le \sqrt{\frac{14S\log(2At/\delta)}{\max\{1, N(s, a)\}}},
$$

where $N(s, a)$ is the number of visits to $(s, a)$ before step $t$ and $\hat r$, $\hat p$ are the empirical estimates. Then for every initial state and every $t \ge 1$, under the law of the run of UCRL2 started there,

$$
\Pr\big[M \notin \mathcal{M}(t)\big] < \frac{\delta}{15t^6}.
$$

## Depends on

- [UCRL2 and extended value iteration](ucrl2-and-extended-value-iteration.md)

## Proof depends on

- [Deviation of the empirical estimates of an MDP at random visit counts](deviation-of-estimates-at-visit-counts.md)

## Related topics

- [Regret bound for UCRL2](ucrl2-regret/regret-bound-for-ucrl2.md): the lemma bounds the part of the regret from the episodes whose confidence set fails

## Sources

- T. Jaksch, R. Ortner and P. Auer, "Near-optimal Regret Bounds for Reinforcement Learning", *Journal of Machine Learning Research* 11 (2010), 1563–1600: Lemma 17 and its proof in Appendix C.1, including the deviation inequality (44); the confidence sets (3) and (4) in Figure 1. [PDF](https://www.jmlr.org/papers/volume11/jaksch10a/jaksch10a.pdf)
- T. Weissman, E. Ordentlich, G. Seroussi, S. Verdú and M. J. Weinberger, "Inequalities for the L1 Deviation of the Empirical Distribution", Technical Report HPL-2003-97 (R.1), HP Laboratories Palo Alto, 2003, Theorem 2.1, inequality (8), with Proposition 4.3 ($\varphi(\pi_P) \ge 2$). [PDF](https://web.archive.org/web/20220123001144/https://www.hpl.hp.com/techreports/2003/HPL-2003-97R1.pdf)
