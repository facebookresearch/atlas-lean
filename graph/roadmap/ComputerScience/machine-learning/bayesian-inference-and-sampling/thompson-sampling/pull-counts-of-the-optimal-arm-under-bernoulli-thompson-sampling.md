# Pull counts of the optimal arm under Bernoulli Thompson sampling

Let $K \ge 2$, and consider a [Bernoulli bandit](bernoulli-environment.md) with $K$ arms of means
$\mu_1, \dots, \mu_K$, numbered so that $\mu_1 > \mu_2 \ge \dots \ge \mu_K$: arm $1$ is the only arm of largest
[mean](../../reinforcement-learning/bandits-and-exploration/multi-armed-bandits/canonical-bandit-model/mean.md). Run [Thompson sampling](thompson-sampling.md) with uniform priors, and for
$t \ge 1$ let $N_{1,t}$ be the [number of pulls](../../reinforcement-learning/bandits-and-exploration/multi-armed-bandits/canonical-bandit-model/pull-count.md) of arm $1$ in the rounds
$1, \dots, t$, under the [law of the run](../../reinforcement-learning/bandits-and-exploration/multi-armed-bandits/stochastic-k-armed-bandits-canonical-history-law-and-regret.md). Then there are a
constant $b \in (0, 1)$, depending on $\mu_1$ and $\mu_2$ only, and a constant $C_b < \infty$, depending on $K$, $\mu_1$
and $\mu_2$, such that

$$
\sum_{t=1}^{\infty} \mathbb{P}\big(N_{1,t} \le t^{b}\big) \le C_b.
$$

## Depends on

- [Bernoulli Thompson sampling](thompson-sampling.md)
- [Bernoulli bandit](bernoulli-environment.md)
- [Mean of an arm](../../reinforcement-learning/bandits-and-exploration/multi-armed-bandits/canonical-bandit-model/mean.md)
- [Pull count of an arm](../../reinforcement-learning/bandits-and-exploration/multi-armed-bandits/canonical-bandit-model/pull-count.md)
- [Stochastic k-armed bandits: canonical history law](../../reinforcement-learning/bandits-and-exploration/multi-armed-bandits/stochastic-k-armed-bandits-canonical-history-law-and-regret.md)

## Proof depends on

None.

## Expansion

A good expansion links pages for the results that the proof (Section 3.3, pp. 8–11) uses:

- the source's Lemma 3, on the samples of the optimal arm (p. 9), proved in Section 3.4 (pp. 11–12);
- Lemma 4 (p. 9), which the source adapts from Lemma 2 of S. Agrawal and N. Goyal, "Analysis of Thompson sampling
  for the multi-armed bandit problem", COLT 2012 (not read; unverified);
- the expression of the distribution function of a beta law with integer parameters through a binomial tail, which the
  source recalls (Section 2, p. 3) from that paper (not read; unverified) and from E. Kaufmann, O. Cappé and A. Garivier,
  "On Bayesian upper confidence bounds for bandit problems", AISTATS 2012 (not read; unverified), and uses in the proof of
  Lemma 3;
- the median of a binomial law with $j$ trials and parameter $y$, which is $\lfloor jy \rfloor$ or $\lceil jy \rceil$,
  used in the proof of Lemma 3 (p. 12).

## Sources

- E. Kaufmann, N. Korda and R. Munos, "Thompson Sampling: An Asymptotically Optimal Finite-Time Analysis", in *Algorithmic Learning Theory (ALT 2012)*, Lecture Notes in Computer Science 7568, Springer, 2012, 199–213; the version read is arXiv:1205.4217v2, whose numbering and pages are used here, <https://arxiv.org/abs/1205.4217v2>: Section 2, the numbering of the arms and the uniform priors (p. 3), and Section 3.1, Proposition 1 (p. 4), proved in Section 3.3 (pp. 8–11) with Lemmas 3 and 4 (p. 9) and Section 3.4 (pp. 11–12). Proposition 1 states that $C_b$ depends on $\mu_1$ and $\mu_2$ only; the page lets it depend on $K$ as well, as the bound at the end of the proof does (Step 8, p. 11).
