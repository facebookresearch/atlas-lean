# Pull-count bound for Bernoulli Thompson sampling

Let $K \ge 2$, and consider a [Bernoulli bandit](bernoulli-environment.md) with $K$ arms of means
$\mu_1, \dots, \mu_K$, numbered so that $\mu_1 > \mu_2 \ge \dots \ge \mu_K$, with $\mu_1 < 1$. Run
[Thompson sampling](thompson-sampling.md) with uniform priors, and let $N_{a,t}$ be the
[number of pulls](../../reinforcement-learning/bandits-and-exploration/multi-armed-bandits/canonical-bandit-model/pull-count.md) of arm $a$ in the rounds $1, \dots, t$, under the
[law of the run](../../reinforcement-learning/bandits-and-exploration/multi-armed-bandits/stochastic-k-armed-bandits-canonical-history-law-and-regret.md). Let

$$
K(p, q) = p \ln \frac{p}{q} + (1 - p) \ln \frac{1 - p}{1 - q}
$$

be the Kullback–Leibler divergence between the Bernoulli laws with parameters $p$ and $q$, the
[binary relative entropy](../../../../InformationTheory/entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/binary-relative-entropy-2.md).
Let $b \in (0, 1)$ and $C_b < \infty$ satisfy $\sum_{t \ge 1} \mathbb{P}(N_{1,t} \le t^b) \le C_b$, as
[the pull counts of the optimal arm](pull-counts-of-the-optimal-arm-under-bernoulli-thompson-sampling.md) provide. Then for
every $\varepsilon > 0$ and every arm $a \ne 1$ there are constants $D(\varepsilon, \mu_1, \mu_a)$,
$N(b, \varepsilon, \mu_1, \mu_a)$ and $N_0(b)$, depending only on the parameters shown, such that for every horizon
$T \ge 2$,

$$
\mathbb{E}[N_{a,T}] \le (1 + \varepsilon) \frac{\ln(T) + \ln\ln(T)}{K(\mu_a, \mu_1)}
  + D(\varepsilon, \mu_1, \mu_a) + N(b, \varepsilon, \mu_1, \mu_a) + N_0(b) + 5 + 2 C_b.
$$

## Depends on

- [Pull counts of the optimal arm under Bernoulli Thompson sampling](pull-counts-of-the-optimal-arm-under-bernoulli-thompson-sampling.md)
- [Bernoulli Thompson sampling](thompson-sampling.md)
- [Bernoulli bandit](bernoulli-environment.md)
- [Pull count of an arm](../../reinforcement-learning/bandits-and-exploration/multi-armed-bandits/canonical-bandit-model/pull-count.md)
- [Stochastic k-armed bandits: canonical history law](../../reinforcement-learning/bandits-and-exploration/multi-armed-bandits/stochastic-k-armed-bandits-canonical-history-law-and-regret.md)
- [Real logarithm](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md)
- [Binary relative entropy](../../../../InformationTheory/entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/binary-relative-entropy-2.md)

## Proof depends on

- [Pull counts of the optimal arm under Bernoulli Thompson sampling](pull-counts-of-the-optimal-arm-under-bernoulli-thompson-sampling.md)
- [Azuma's inequality](../../../../Probability/concentration-inequalities/azuma-s-inequality/azuma-inequality.md)

## Expansion

A good expansion links pages for the results that the proof (Section 3.2, pp. 4–7) takes from other papers:

- the expression of the distribution function of a beta law with integer parameters through a binomial tail, which the
  source recalls (Section 2, p. 3) from S. Agrawal and N. Goyal, "Analysis of Thompson sampling for the multi-armed
  bandit problem", COLT 2012 (not read; unverified), and from E. Kaufmann, O. Cappé and A. Garivier, "On Bayesian upper
  confidence bounds for bandit problems", AISTATS 2012 (not read; unverified);
- the comparison of the Bayes-UCB and KL-UCB indices, $q_{a,t} < u_{a,t}$, which the source takes (Section 2, p. 3)
  from the latter paper (not read; unverified);
- the bound $D(\varepsilon, \mu_1, \mu_a)$ on the last sum of the proof of Lemma 2, which the source takes (p. 7) from
  O.-A. Maillard, R. Munos and G. Stoltz, "A finite-time analysis of multi-armed bandits problems with Kullback–Leibler
  divergences", COLT 2011 (not read; unverified).

## Sources

- E. Kaufmann, N. Korda and R. Munos, "Thompson Sampling: An Asymptotically Optimal Finite-Time Analysis", in *Algorithmic Learning Theory (ALT 2012)*, Lecture Notes in Computer Science 7568, Springer, 2012, 199–213; the version read is arXiv:1205.4217v2, whose numbering and pages are used here, <https://arxiv.org/abs/1205.4217v2>: the divergence $K(p, q)$ (p. 2), Section 2, the numbering of the arms, the uniform priors, the beta–binomial relation and the comparison of the indices (p. 3), and Section 3.1, Theorem 2 (p. 4), proved in Section 3.2 (pp. 4–7), whose constants are those of its Proposition 1 (p. 4). Theorem 2 takes $b$ and $C_b$ from Proposition 1; the page takes any pair with that summability, which is all the proof (pp. 5–7) uses. Theorem 2 does not state a range of horizons; the page takes $T \ge 2$. The page assumes $\mu_1 < 1$.
