# Lai-Robbins asymptotic lower bound

Let $\mathcal{E} = \mathcal{M}_1 \times \dots \times \mathcal{M}_k$ be a class of $k$-armed stochastic bandits
whose arm distributions have finite means. A policy is consistent over $\mathcal{E}$ if
$R_n(\nu) = o(n^p)$ for every $\nu \in \mathcal{E}$ and every $p > 0$. For $P \in \mathcal{M}_i$ and $\mu^*$
define $d_{\inf}(P, \mu^*, \mathcal{M}_i) = \inf\{\mathrm{KL}(P, P') : P' \in \mathcal{M}_i,\ \mu(P') > \mu^*\}$,
with $\inf \emptyset = \infty$. For every consistent policy, every $\nu \in \mathcal{E}$ and every
suboptimal arm $i$ (gap $\Delta_i > 0$),
$\liminf_{n \to \infty} \mathbb{E}[T_i(n)] / \log n \ge 1 / d_{\inf}(P_i, \mu^*, \mathcal{M}_i)$ (with $1/\infty = 0$
and $1/0 = \infty$), and hence
$\liminf_{n \to \infty} R_n / \log n \ge \sum_{i : \Delta_i > 0} \Delta_i / d_{\inf}(P_i, \mu^*, \mathcal{M}_i)$.
For the class of Gaussian arms with unit variance, $d_{\inf} = \Delta_i^2/2$ and the bound becomes
$\sum_{i : \Delta_i > 0} 2/\Delta_i$.

## Depends on

- [Stochastic k-armed bandits: canonical history law](stochastic-k-armed-bandits-canonical-history-law-and-regret.md)
- [Regret of a bandit policy](canonical-bandit-model/regret.md)
- [Policy for a stochastic bandit](canonical-bandit-model/policy.md)
- [Stochastic k-armed bandit](canonical-bandit-model/stochastic-bandit.md)
- [Pull count of an arm](canonical-bandit-model/pull-count.md)
- [Bandits with finite means](canonical-bandit-model/has-finite-means.md)
- [Mean of an arm](canonical-bandit-model/mean.md)
- [Largest mean of a bandit](canonical-bandit-model/max-mean.md)
- [Relative entropy of measures](../../../../InformationTheory/entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/kl-div.md)
- [Real logarithm](../../../../Analysis/special-functions/elementary-transcendental-functions/real-logarithm/log.md)
- [Real power of a real number](../../../../Analysis/special-functions/elementary-transcendental-functions/real-powers/rpow.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Divergence decomposition for stochastic bandits](divergence-decomposition-for-stochastic-bandits.md)
- [Bretagnolle–Huber inequality](../../../../InformationTheory/information-inequalities/total-variation-and-pinsker-s-inequality/bretagnolle-huber-inequality.md)
- [Regret decomposition for stochastic bandits](regret-decomposition-for-stochastic-bandits.md)
- [Kullback–Leibler divergence between real Gaussians](../../../../InformationTheory/information-inequalities/gaussian-channels-and-kl-divergence/kullback-leibler-divergence-between-real-gaussia/kl-div-gaussian-real.md)

## Sources

- T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020 (author copy), Definition 16.1 (consistency), the definition of $d_{\inf}$ and Theorem 16.2, whose proof establishes the bound on $\mathbb{E}[T_i(n)]$; Section 16.1 also treats the unit-variance Gaussian class. <https://tor-lattimore.com/downloads/book/book.pdf>
