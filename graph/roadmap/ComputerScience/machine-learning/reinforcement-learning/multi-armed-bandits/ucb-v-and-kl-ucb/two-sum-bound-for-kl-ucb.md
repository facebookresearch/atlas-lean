# Two-sum bound for generic KL-UCB

Run generic KL-UCB on $K\ge 2$ arms with laws $\nu_b$ in the model $\mathcal D$, map $\Pi_{\mathcal D}$ and
nondecreasing exploration function $f$. Let $m$ denote the mean of a law, $\mu_b=m(\nu_b)$ and
$\mu^\star=\max_b\mu_b$. Fix any optimal arm $a^\star$ and any arm $a$ with $\mu_a<\mu^\star$. Let $T\ge K$
be an integer horizon. Write $U_b(t)$ for the index after round $t$, and $N_a(T)$ for the number of pulls of $a$
through round $T$.

For $n\ge1$, let $\widehat\nu_{a,n}$ be the empirical law of the first $n$ entries of arm $a$'s reward stack,
whether or not the run uses all of them. Use the comparison sets $\mathcal C$ for the same model and map. Put

$$
D_a=\inf\{\mathrm{KL}(\nu_a,\rho):\rho\in\mathcal D,\ m(\rho)>\mu^\star\},
\qquad n_0=\left\lceil\frac{f(T)}{D_a}\right\rceil.
$$

Suppose $0<D_a<\infty$, $f(t)>0$ for $K\le t\le T$, and the events below are measurable. For a real comparison level
$\mu^\dagger\le\mu^\star$,

$$
\begin{aligned}
\mathbb E[N_a(T)]\le{}&\frac{f(T)}{D_a}+2
 +\sum_{t=K}^{T-1}\mathbb P\{U_{a^\star}(t)\le\mu^\dagger\}\\
 &+\sum_{n=n_0+1}^{\infty}\mathbb P\{\widehat\nu_{a,n}\in\mathcal C_{\mu^\dagger,f(T)/n}\}.
\end{aligned}
$$

The first sum is empty when $T=K$. The second is a nonnegative series, allowed to be infinite. The comparison
level affects both events, but the cutoff uses the optimal mean, not the comparison level.

## Depends on

- [Generic KL-UCB policy](generic-kl-ucb.md)
- [KL-UCB comparison set](kl-ucb-comparison-set.md)
- [Stochastic k-armed bandit](../canonical-bandit-model/stochastic-bandit.md)
- [Bandits with finite means](../canonical-bandit-model/has-finite-means.md)
- [Mean of an arm](../canonical-bandit-model/mean.md)
- [Largest mean of a bandit](../canonical-bandit-model/max-mean.md)
- [Pull count of an arm](../canonical-bandit-model/pull-count.md)
- [Reward-stack model of a stochastic bandit](../reward-stack-model-of-a-stochastic-bandit.md)
- [Empirical measure of a sample](../../../../../Probability/large-deviations/sanov-s-theorem/sample-empirical-measure.md)
- [Probability measure](../../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Expected value of a random variable](../../../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)
- [Relative entropy of measures](../../../../../InformationTheory/entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/kl-div.md)

## Proof depends on

- [Expectation of a sum of indicators](../../../../../Probability/laws-of-large-numbers/strong-law-of-large-numbers/indicator-sums/integral-partial-sum-indicators.md)
- [Monotonicity of a measure](../../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure-mono.md)
- [Countable subadditivity of a measure](../../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure-i-union-le.md)
- [Finite additivity of a measure](../../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure-bi-union-finset.md)

## Sources

- O. Cappé, A. Garivier, O.-A. Maillard, R. Munos and G. Stoltz, *Kullback–Leibler upper confidence bounds for optimal sequential allocation*, *The Annals of Statistics* 41(3) (2013), 1516–1541, [arXiv:1210.1136v4](https://arxiv.org/pdf/1210.1136v4) (reprint pagination), (2), p. 3 (information number), §§2.1–2.2, pp. 5–7 (counts and observations in pull order), and §3.1, (5)–(10), pp. 9–10 (split, counting by pull number, cutoff and bound). The positivity, finiteness and measurability conditions specify where this page reads the displayed probabilities and real quotient. Only the inequality in (10) is used, not a claim that both sums are small for arbitrary parameters.
- A. Garivier and O. Cappé, [*The KL-UCB Algorithm for Bounded Stochastic Bandits and Beyond*](https://proceedings.mlr.press/v19/garivier11a/garivier11a.pdf), COLT 2011, PMLR 19, 359–376, §2, p. 362, for indexing rewards by pull number in the bounded case.
