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
[binary relative entropy](../../../../InformationTheory/entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/binary-relative-entropy-2.md),
with the convention $0 \ln 0 = 0$.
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
- [Mean of an arm](../../reinforcement-learning/bandits-and-exploration/multi-armed-bandits/canonical-bandit-model/mean.md)
- [Pull count of an arm](../../reinforcement-learning/bandits-and-exploration/multi-armed-bandits/canonical-bandit-model/pull-count.md)
- [Stochastic k-armed bandits: canonical history law](../../reinforcement-learning/bandits-and-exploration/multi-armed-bandits/stochastic-k-armed-bandits-canonical-history-law-and-regret.md)
- [Real logarithm](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md)
- [Real power of a real number](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow.md)
- [Binary Relative Entropy](../../../../InformationTheory/entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/binary-relative-entropy-2.md)

## Proof depends on

- [Reward-stack model of a stochastic bandit](../../reinforcement-learning/bandits-and-exploration/multi-armed-bandits/reward-stack-model-of-a-stochastic-bandit.md)
- [Equality in law of the reward-stack and canonical bandit models](../../reinforcement-learning/bandits-and-exploration/multi-armed-bandits/equality-in-law-of-the-reward-stack-and-canonical-bandit-models.md)
- [Independent Beta draws of Bernoulli Thompson sampling](thompson-draw.md)
- [Conditional allocation of Bernoulli Thompson sampling in the canonical bandit model](cond-distrib-thompson-sampling.md)
- [The Bayes-UCB quantile is at most the KL-UCB index](bayes-ucb-quantile-le-kl-ucb-index.md)
- [Quantile inversion under a continuous cdf](../../../../Probability/distributions/distribution-functions/quantile-function-and-inverse-transform-sampling/cdf-cdf-quantile-eq-of-continuous.md)
- [Distribution function of a beta law with integer parameters](../../../../Probability/distributions/continuous/beta-laws-and-order-statistics/beta-measure-nat-real-iic.md)
- [Inverse transform sampling](../../../../Probability/distributions/distribution-functions/quantile-function-and-inverse-transform-sampling/inverse-transform-sampling/map-cdf-quantile-restrict-icc.md)
- [Lower-tail Hoeffding inequality for averages](../../../../Probability/concentration-inequalities/hoeffding-s-inequality/measure-real-avg-sub-le-neg-le.md)
- [Convexity of the binary relative entropy](../../../../InformationTheory/entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/convexity-of-the-binary-relative-entropy.md)

## Expansion

A good expansion links a page for the bound on the last sum in the proof of Lemma 2 of the source
(§3.2, step 3, p. 7 of the arXiv version). Write $\widehat\mu_{a,s}$ for the mean of the first $s$ rewards of
arm $a$, $K^+(x, y) = K(x, y)$ for $x \le y$ and $K^+(x, y) = 0$ for $x > y$, and
$K_{T,a}(\varepsilon) = (1 + \varepsilon)(\ln(T) + \ln\ln(T))/K(\mu_a, \mu_1)$. The bound needed is

$$
\sum_{s = \lfloor K_{T,a}(\varepsilon) \rfloor + 1}^{T}
  \mathbb{P}\left(K^+(\widehat\mu_{a,s}, \mu_1) \le \frac{K(\mu_a, \mu_1)}{1 + \varepsilon/2}\right)
  \le D(\varepsilon, \mu_1, \mu_a),
$$

with $D(\varepsilon, \mu_1, \mu_a)$ independent of $T$. The source takes it (p. 7) from O.-A. Maillard, R. Munos and
G. Stoltz, COLT 2011, whose proof of Theorem 3, steps 4–5 (pp. 504–506), bounds the corresponding sum for the full
divergence $K$ in place of $K^+$.

A good expansion also states three facts that the proof uses:

- for $T \ge 3$ and $1 \le t < T$, the auxiliary upper index of arm $a$ after $t$ rounds is $1$ when arm $a$ has
  no pulls or only successes in those rounds, and otherwise it is the KL-UCB index of the Bayes-UCB comparison,
  with $m = N_{a,t}$, $s$ the number of successes of arm $a$ in those rounds and level $\gamma = 1/(t \ln(T))$;
- for every integer $k \ge 0$, at most one round $t + 1 \le T$ that selects arm $a$ has $N_{a,t} = k$;
- the horizon $T = 2$ is handled by $N_{a,2} \le 2$; for $T \ge 3$ the first round is counted separately, and the level
  $\gamma = 1/(t \ln(T))$ lies in $(0, 1)$ for $1 \le t < T$.

## Related topics

- [Bernoulli parameter posterior after an adaptive history](bernoulli-history-posterior.md)
- [Tail sum for small one-sided empirical KL divergence](one-sided-empirical-kl-tail-sum.md)

## Sources

- E. Kaufmann, N. Korda and R. Munos, [*Thompson Sampling: An Asymptotically Optimal Finite Time Analysis*](https://arxiv.org/pdf/1205.4217v2),
  arXiv:1205.4217v2 (2012), §§1–2 (pp. 1–3) for the model, divergence and priors,
  §3.1, Proposition 1 and Theorem 2 (p. 4) for the summability condition and pull bound.
  Theorem 2 refers to the constants of Proposition 1. This page takes any pair satisfying
  that condition, assumes $\mu_1<1$ and takes $T\ge2$; the theorem states no minimum
  horizon. In §3.2, step 1 (p. 5) uses the non-strict index comparison, though §2 gives
  a strict sign. Step 2 (pp. 5–6) uses the beta–binomial identity and Hoeffding's bound;
  step 3 (pp. 6–7) ends with the sum after (6). Only the existence of $D$ in Theorem 2
  is asserted here, not the formula following that sum.
- E. Kaufmann, N. Korda and R. Munos, [*Thompson Sampling: An Asymptotically Optimal Finite-Time Analysis*](https://doi.org/10.1007/978-3-642-34106-9_18),
  ALT 2012, LNCS 7568, Springer, pp. 199–213 (not read; unverified).
- S. Agrawal and N. Goyal, [*Analysis of Thompson Sampling for the Multi-armed Bandit Problem*](https://proceedings.mlr.press/v23/agrawal12/agrawal12.pdf),
  COLT 2012, PMLR 23, §1.2, Algorithm 1 (p. 39.3), for the policy and timing of the draws;
  Appendix B, Fact 1 (p. 39.14), for the beta–binomial identity.
- E. Kaufmann, O. Cappé and A. Garivier, [*On Bayesian Upper Confidence Bounds for Bandit Problems*](https://proceedings.mlr.press/v22/kaufmann12/kaufmann12.pdf),
  AISTATS 2012, PMLR 22, Lemma 1 and the identity preceding (4) (p. 596), for the upper
  comparison and the beta–binomial identity.
- O.-A. Maillard, R. Munos and G. Stoltz, [*A Finite-Time Analysis of Multi-armed Bandits Problems with Kullback-Leibler Divergences*](https://proceedings.mlr.press/v19/maillard11a/maillard11a.pdf),
  COLT 2011, PMLR 19, proof of Theorem 3, steps 4–5 (pp. 504–506), cited on p. 7 of
  the arXiv version. Step 4 uses a sublevel set of the full divergence, not the
  one-sided divergence in the last sum of the Thompson sampling proof.
- A. Garivier and O. Cappé, [*The KL-UCB Algorithm for Bounded Stochastic Bandits and Beyond*](https://proceedings.mlr.press/v19/garivier11a/garivier11a.pdf),
  COLT 2011, PMLR 19, §2 (p. 362), for the convention $0 \ln 0 = 0$.
