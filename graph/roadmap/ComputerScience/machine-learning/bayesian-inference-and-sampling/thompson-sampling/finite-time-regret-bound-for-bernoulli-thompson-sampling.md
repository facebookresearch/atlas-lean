# Finite-time regret bound for Bernoulli Thompson sampling

Let $K \ge 2$, and consider a [Bernoulli bandit](bernoulli-environment.md) with $K$ arms: arm $a$ gives rewards with the
Bernoulli distribution $\mathcal{B}(\mu_a)$, $\mu^* = \max_a \mu_a$ and $\Delta_a = \mu^* - \mu_a$. Assume that a single
arm has the largest mean, and that $\mu^* < 1$. Let $R(T)$ be the [regret](../../reinforcement-learning/multi-armed-bandits/canonical-bandit-model/regret.md)
over $T$ rounds of [Thompson sampling](thompson-sampling.md) with uniform priors, and let

$$
K(p, q) = p \ln \frac{p}{q} + (1 - p) \ln \frac{1 - p}{1 - q}
$$

be the Kullback–Leibler divergence between $\mathcal{B}(p)$ and $\mathcal{B}(q)$, the
[binary relative entropy](../../../../InformationTheory/entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/binary-relative-entropy-2.md).
Then each $\varepsilon > 0$ has a constant $C(\varepsilon, \mu_1, \dots, \mu_K)$, depending on $\varepsilon$ and the
means alone, with, for all horizons $T \ge 2$,

$$
R(T) \le (1 + \varepsilon) \sum_{a : \mu_a \ne \mu^*} \frac{\Delta_a \big(\ln(T) + \ln\ln(T)\big)}{K(\mu_a, \mu^*)}
  + C(\varepsilon, \mu_1, \dots, \mu_K).
$$

## Depends on

- [Bernoulli Thompson sampling](thompson-sampling.md)
- [Bernoulli bandit](bernoulli-environment.md)
- [Mean of an arm](../../reinforcement-learning/multi-armed-bandits/canonical-bandit-model/mean.md)
- [Largest mean of a bandit](../../reinforcement-learning/multi-armed-bandits/canonical-bandit-model/max-mean.md)
- [Regret of a bandit policy](../../reinforcement-learning/multi-armed-bandits/canonical-bandit-model/regret.md)
- [Real logarithm](../../../../Analysis/special-functions/elementary-transcendental-functions/real-logarithm/log.md)
- [Binary relative entropy](../../../../InformationTheory/entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/binary-relative-entropy-2.md)

## Proof depends on

- [Regret decomposition for stochastic bandits](../../reinforcement-learning/multi-armed-bandits/regret-decomposition-for-stochastic-bandits.md)
- [Azuma's inequality](../../../../Probability/concentration-inequalities/azuma-s-inequality/azuma-inequality.md)

The source obtains the bound from its Eq. (1), which writes the regret through the expected pull counts, and from its
Theorem 2, which bounds the expected pull count of each suboptimal arm and is proved with its Proposition 1 (Eq. (1),
p. 1; Theorem 2 and Proposition 1, p. 4). The proof links the Beta posteriors to binomial laws (p. 3) and uses
Hoeffding's inequality for a bounded martingale difference sequence (p. 6).

## Sources

- E. Kaufmann, N. Korda and R. Munos, "Thompson Sampling: An Asymptotically Optimal Finite-Time Analysis", in *Algorithmic Learning Theory (ALT 2012)*, Lecture Notes in Computer Science 7568, Springer, 2012, 199–213; the version read is arXiv:1205.4217v2, whose numbering and pages are used here, <https://arxiv.org/abs/1205.4217v2>: Section 1, the Bernoulli arms and Eq. (1) (p. 1), the divergence $K(p, q)$ and Thompson sampling with a uniform prior (p. 2), Theorem 1 (p. 3), and Section 2, the assumption, made for the rest of the paper, that the first action is the only optimal one, and the Beta posteriors (p. 3). Its divergence $K(\mu_a, \mu^*)$ is finite when $\mu^* < 1$, as here. Theorem 1 does not state a range of horizons; the page takes $T \ge 2$, since $\ln \ln T$ is undefined at $T = 1$.
