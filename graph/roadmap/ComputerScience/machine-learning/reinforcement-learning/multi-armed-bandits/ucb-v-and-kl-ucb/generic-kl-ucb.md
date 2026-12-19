# Generic KL-UCB policy

Consider a stochastic bandit with $K \ge 2$ arms. Their reward laws belong to a model $\mathcal D$ of probability
laws with finite means on an interval or discrete subset $S$ of $\mathbb R$. Write $m(\rho)$ for the mean of a model
law $\rho$, and $\mathcal M_1(S)$ for all probability laws on $S$. Fix a map
$\Pi_{\mathcal D}:\mathcal M_1(S)\to\mathcal D$ and a nondecreasing function $f:\mathbb N\to\mathbb R$.

Pull each arm once. After $t\ge K$ rounds, arm $a$ has been pulled $N_a(t)$ times. Write $\widehat\nu_a(t)$ for
the empirical law of those rewards, giving each observation weight $1/N_a(t)$. The index of $a$ is

$$
U_a(t)=\sup\left\{m(\rho):\rho\in\mathcal D,\quad
  \mathrm{KL}\big(\Pi_{\mathcal D}(\widehat\nu_a(t)),\rho\big)\le \frac{f(t)}{N_a(t)}\right\}.
$$

Here $\mathrm{KL}$ is relative entropy. For a horizon $T\ge K$, at each $t=K,\ldots,T-1$ choose any arm attaining
$\max_a U_a(t)$ for round $t+1$. For $T=K$ only the initial pulls take place. This page takes the supremum in the
extended reals, with $\sup\varnothing=-\infty$, and considers choices that define a measurable policy.

## Depends on

- [Stochastic k-armed bandit](../canonical-bandit-model/stochastic-bandit.md)
- [Bandits with finite means](../canonical-bandit-model/has-finite-means.md)
- [Mean of an arm](../canonical-bandit-model/mean.md)
- [History of a bandit interaction](../canonical-bandit-model/history.md)
- [Policy for a stochastic bandit](../canonical-bandit-model/policy.md)
- [Pull count of an arm](../canonical-bandit-model/pull-count.md)
- [Probability measure](../../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Expected value of a random variable](../../../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)
- [Empirical measure of a sample](../../../../../Probability/large-deviations/sanov-s-theorem/sample-empirical-measure.md)
- [Relative entropy of measures](../../../../../InformationTheory/entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/kl-div.md)

## Proof depends on

None.

## Sources

- O. Cappé, A. Garivier, O.-A. Maillard, R. Munos and G. Stoltz, *Kullback–Leibler upper confidence bounds for optimal sequential allocation*, *The Annals of Statistics* 41(3) (2013), 1516–1541, [arXiv:1210.1136v4](https://arxiv.org/pdf/1210.1136v4) (reprint pagination), §§2–2.2, pp. 5–7 (model, pull counts and empirical laws), and §3, Algorithm 1 and (4), p. 7 (index and selection). The extended-real convention is local to this page.
