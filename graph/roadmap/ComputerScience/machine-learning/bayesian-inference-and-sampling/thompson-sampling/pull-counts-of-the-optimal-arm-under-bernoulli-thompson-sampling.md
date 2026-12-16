# Pull counts of the optimal arm under Bernoulli Thompson sampling

Let $K \ge 2$, and consider a [Bernoulli bandit](bernoulli-environment.md) with $K$ arms of means
$\mu_1, \dots, \mu_K$, numbered so that $\mu_1 > \mu_2 \ge \dots \ge \mu_K$: arm $1$ is the only arm of largest
[mean](../../reinforcement-learning/multi-armed-bandits/canonical-bandit-model/mean.md). Run [Thompson sampling](thompson-sampling.md) with uniform priors, and for
$t \ge 1$ let $N_{1,t}$ be the [number of pulls](../../reinforcement-learning/multi-armed-bandits/canonical-bandit-model/pull-count.md) of arm $1$ in the rounds
$1, \dots, t$, under the [law of the run](../../reinforcement-learning/multi-armed-bandits/stochastic-k-armed-bandits-canonical-history-law-and-regret.md). Then there are
constants $b \in (0, 1)$ and $C_b < \infty$, depending on $\mu_1$ and $\mu_2$ only, such that

$$
\sum_{t=1}^{\infty} \mathbb{P}\big(N_{1,t} \le t^{b}\big) \le C_b.
$$

## Depends on

- [Bernoulli Thompson sampling](thompson-sampling.md)
- [Bernoulli bandit](bernoulli-environment.md)
- [Mean of an arm](../../reinforcement-learning/multi-armed-bandits/canonical-bandit-model/mean.md)
- [Pull count of an arm](../../reinforcement-learning/multi-armed-bandits/canonical-bandit-model/pull-count.md)
- [Stochastic k-armed bandits: canonical history law](../../reinforcement-learning/multi-armed-bandits/stochastic-k-armed-bandits-canonical-history-law-and-regret.md)

## Proof depends on

- [Distribution function of a beta law with integer parameters as a binomial tail](beta-distribution-function-as-a-binomial-tail.md)

## Sources

- E. Kaufmann, N. Korda and R. Munos, "Thompson Sampling: An Asymptotically Optimal Finite-Time Analysis", in *Algorithmic Learning Theory (ALT 2012)*, Lecture Notes in Computer Science 7568, Springer, 2012, 199–213; the version read is arXiv:1205.4217v2, whose numbering and pages are used here, <https://arxiv.org/abs/1205.4217v2>: Section 2, the numbering of the arms and the uniform priors (p. 3), and Section 3.1, Proposition 1 (p. 4), proved in Section 3.3 (pp. 8–11).
