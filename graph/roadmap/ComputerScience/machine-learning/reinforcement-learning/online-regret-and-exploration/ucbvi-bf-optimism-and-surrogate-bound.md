# Optimism and the surrogate regret bound for UCBVI-BF

Consider UCBVI with the Bernstein–Freedman bonus in a stationary episodic Markov decision
process with $S$ states, $A$ actions and known deterministic rewards in $[0,1]$. Let $H$ be
the horizon and $K$ the number of episodes, with $S,A,H,K$ positive integers. Write $T=KH$
and $L'=\ln(5SAT/\delta)$ for $0<\delta<1$, as in Algorithm 4 and §B.4 of the supplement.

Azar, Osband and Munos use a common concentration event of probability at least $1-\delta$
(Lemma 1). Their optimism target is $V_{k,h}(x)\ge V_h^\star(x)$ for every episode $k$,
stage $h$ and state $x$, where $V_{k,h}$ is the computed value and $V_h^\star$ the optimal
value. Their target for the surrogate regret under concentration and optimism is (62):

$$
\widetilde{\mathrm{Regret}}(K)
\le 30L'\sqrt{HSAT}+2500H^2S^2A(L')^2+4H\sqrt{TL'}.
$$

## Depends on

- [Episodic Markov decision process with stage-dependent transitions](episodic-mdp-with-stage-dependent-transitions.md)
- [Stationary episodic Markov decision process](is-stationary.md)
- [Online episodic learning and regret](online-episodic-learning-and-regret.md)
- [Upper confidence bound value iteration (UCBVI)](upper-confidence-bound-value-iteration.md)
- [Value of a Markov policy in a tabular episodic MDP](value.md)
- [Optimal value of a tabular episodic MDP](optimal-value.md)
- [Surrogate regret of UCBVI](ucbvi-surrogate-regret.md)
- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Real logarithm](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md)
- [Real square root](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt.md)

## Proof depends on

- [Bellman equations and value bounds of a Markov policy in a tabular episodic MDP](value-bellman.md)
- [Bellman optimality recursion and greedy optimal policies in a tabular episodic MDP](optimal-value-bellman.md)
- [Bernstein's inequality](../../../../Probability/concentration-inequalities/sub-exponential-variables-and-bernstein-s-inequa/bernstein-inequality.md)
- [Maurer and Pontil's one-sided empirical Bernstein inequality](maurer-pontil-empirical-bernstein.md)
- [L¹ deviation inequality for the empirical distribution](../../../../Probability/concentration-inequalities/hoeffding-s-inequality/measure-real-le-empirical-l1-dist-le.md)
- [Azuma-Hoeffding inequality for adaptive processes with bounded conditional ranges](../../../../Probability/concentration-inequalities/adaptive-martingale-tail-bounds/azuma-hoeffding-bounded-conditional-ranges.md)
- [Freedman's maximal inequality for adaptive supermartingales](../../../../Probability/concentration-inequalities/adaptive-martingale-tail-bounds/freedman-maximal-inequality.md)
- [Law of total variance for episodic returns](law-of-total-variance-for-episodic-returns.md)

## Expansion

- Specify the simultaneous event of §B.4 and the probability estimate in Lemma 1, including the visit counts for which each empirical estimate is defined.
- Check the variance normalization and the denominator in (10) against Maurer and Pontil's Theorem 4 before using that estimate.
- Separate the variance comparison of Lemma 2, the single-episode recursion of Lemma 3 and the accumulated errors in Lemmas 4–7.
- Bound the sums of next-state variances, estimation errors and bonuses as in Lemmas 8–12, distinguishing the played policies from the optimal policy.
- Reconcile the dependence on the action count in (61) and (62) before deriving the surrogate regret estimate of Lemma 14 from Lemma 13.
- Specify the visit-restricted estimates of Lemmas 16 and 17 and the backward induction for optimism in Lemma 19, including states not yet visited at a given stage.

## Sources

- M. G. Azar, I. Osband and R. Munos, [*Minimax Regret Bounds for Reinforcement Learning*](https://proceedings.mlr.press/v70/azar17a/azar17a.pdf), ICML 2017, PMLR 70, §3, Algorithm 4, and §5.2, steps 3′ and 4′.
- M. G. Azar, I. Osband and R. Munos, [*Minimax Regret Bounds for Reinforcement Learning*, supplementary material](https://proceedings.mlr.press/v70/azar17a/azar17a-supp.pdf), ICML 2017, PMLR 70, §B.4, Lemma 1, (9)–(14) and (25)–(30); §C, Lemmas 2–14, 16, 17 and 19.
- M. G. Azar, I. Osband and R. Munos, *Minimax Regret Bounds for Reinforcement Learning*, [arXiv:1703.05449v2](https://arxiv.org/pdf/1703.05449v2), Appendices B and C, especially §C.2 (combination of Lemmas 1, 14 and 19).
- A. Maurer and M. Pontil, [*Empirical Bernstein Bounds and Sample Variance Penalization*](https://www.cs.mcgill.ca/~colt2009/papers/012.pdf), COLT 2009, §1.1, Theorem 4 (the inequality cited in the proof of Lemma 1).
- T. Weissman, E. Ordentlich, G. Seroussi, S. Verdú and M. J. Weinberger, *Inequalities for the L1 Deviation of the Empirical Distribution*, HP Laboratories, technical report HPL-2003-97 (R.1), 2003, Theorem 2.1, (8), and Proposition 4.3 (not read; unverified).
