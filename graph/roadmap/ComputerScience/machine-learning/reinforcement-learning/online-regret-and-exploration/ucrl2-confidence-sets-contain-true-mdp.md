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


- [Two-sided Hoeffding inequality for averages of bounded variables](../../../../Probability/concentration-inequalities/hoeffding-s-inequality/measure-real-abs-avg-sub-ge-le.md)
- [Binary-divergence tail bound for an empirical transition law](../markov-decision-processes/transition-tail-by-binary-divergence.md)
- [Exponent factor for finite-state transition concentration](../markov-decision-processes/transition-concentration-factor.md)

## Expansion

The binary-divergence tail bound is Weissman et al., equation (7). The remaining concentration step is to pass from (7) to (8): Propositions 4.1 and 4.2 supply the binary-divergence comparisons in equations (17)–(18), and Proposition 4.3 supplies the monotonicity of the linked factor $\varphi$ in equation (19). For a law $p$ on a finite state set $E$ of size $m$, set $p(B)=\sum_{x\in B}p(x)$ and $\pi_p=\max_{B\subseteq E}\min\{p(B),1-p(B)\}$. Equation (8) gives $(2^m-2)\exp(-n\varphi(\pi_p)\varepsilon^2/4)$ as an upper bound on the probability that the empirical law from $n$ independent draws differs from $p$ by at least $\varepsilon$ in $\ell_1$ distance. Proposition 4.3 and $\varphi(1/2)=2$ then give $\varphi(\pi_p)\ge2$ and the distribution-free bound $(2^m-2)\exp(-n\varepsilon^2/2)$. The three propositions, equation (8), and this specialization are not represented by separate pages.

For a fixed state-action pair and a fixed positive count $n$, use the distribution-free bound with $m=S$ at $\varepsilon=\sqrt{(2/n)\log(2^S20SAt^7/\delta)}$. It gives transition failure probability at most $\delta/(20SAt^7)$, and this threshold is no greater than $\sqrt{(14S/n)\log(2At/\delta)}$. The linked two-sided Hoeffding inequality at $\varepsilon_r=\sqrt{\log(120SAt^7/\delta)/(2n)}$ gives reward failure probability at most $\delta/(60SAt^7)$, and the threshold is no greater than $\sqrt{(7/(2n))\log(2SAt/\delta)}$. The fixed-count substitutions and radius comparisons are not separate graph results.

For adaptive visits, realize each pair's observations as prefixes of streams with the required independent, identically distributed reward and next-state samples in their respective marginals. On the event that the pair has been visited exactly $n$ times before $t$, its estimates equal the estimates from the first $n$ draws. Bound the intersection of this count event with estimation failure by the unconditional failure probability for that prefix; conditioning on the count need not preserve the sample law. With no visits, Figure 1 sets both estimates to zero, so the reward error is at most $1$ and the transition error is exactly $1$, while both radii exceed $1$. A union bound over the $SA$ pairs and positive counts $1\le n\le t-1$ gives at most $(t-1)\delta/(15t^7)<\delta/(15t^6)$, also covering the empty union at $t=1$. The stream argument, the zero-visit case, and the union bound are not separate graph results.

Jaksch, Ortner and Auer, Section 4.2, equation (9), uses the confidence estimate at episode starts to control the failed-confidence contribution to regret at the $\sqrt{T}$ scale. That regret estimate is downstream of the confidence lemma and is not established by these pages.

## Sources

- T. Jaksch, R. Ortner and P. Auer, "Near-optimal Regret Bounds for Reinforcement Learning", *Journal of Machine Learning Research* 11 (2010), 1563–1600: Lemma 17 and its proof in Appendix C.1, including the deviation inequality (44); the confidence sets (3) and (4) in Figure 1. [PDF](https://www.jmlr.org/papers/volume11/jaksch10a/jaksch10a.pdf)
- T. Weissman, E. Ordentlich, G. Seroussi, S. Verdú and M. J. Weinberger, "Inequalities for the L1 Deviation of the Empirical Distribution", Technical Report HPL-2003-97 (R.1), HP Laboratories Palo Alto, 2003, Theorem 2.1, inequality (8), with Proposition 4.3 ($\varphi(\pi_P) \ge 2$). [PDF](https://web.archive.org/web/20220123001144/https://www.hpl.hp.com/techreports/2003/HPL-2003-97R1.pdf)
