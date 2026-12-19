# Pull-count bound for kl-UCB with bounded rewards

Consider a stochastic bandit with $K\ge2$ arms. Each pull of arm $a$ gives an independent draw from its law on
$[0,1]$, of mean $\mu_a$. Set $\mu^\star=\max_a\mu_a$. The rewards need not be Bernoulli. The divergence used
for the index is the Bernoulli one,

$$
d(p,q)=p\log\frac{p}{q}+(1-p)\log\frac{1-p}{1-q},\qquad p,q\in[0,1],
$$

with a zero numerator contributing zero and a positive numerator over zero contributing $+\infty$.
Run [kl-UCB for bounded rewards](kl-ucb-for-bounded-rewards.md) with exploration coefficient $c=3$:

$$
f(t)=\log t+3\log\log t\quad(t\ge3),\qquad f(1)=f(2)=f(3).
$$

Fix an integer horizon $T\ge3$. Pull each arm once, then for $t=K,\ldots,T-1$ choose any arm maximizing
this index for round $t+1$:

$$
U_a(t)=\sup\{q\in[0,1]:N_a(t)\,d(\widehat\mu_a(t),q)\le f(t)\},
$$

where $N_a(t)$ counts pulls of arm $a$ through round $t$ and $\widehat\mu_a(t)$ is their average reward.
For each suboptimal arm $a$ with $0<\mu_a<\mu^\star<1$, write

$$
D=d(\mu_a,\mu^\star),\qquad L=\log\frac{\mu^\star(1-\mu_a)}{\mu_a(1-\mu^\star)}.
$$

The bound of Corollary 1 is

$$
\begin{aligned}
\mathbb E[N_a(T)]\le{}&\frac{\log T}{D}
 +\frac{\sqrt{2\pi}\,L}{D^{3/2}}\sqrt{\log T+3\log\log T}\\
 &+\left(4e+\frac{3}{D}\right)\log\log T+\frac{2L^2}{D^2}+6.
\end{aligned}
$$

The expectation includes any randomization of the policy. The real-valued formula is for
$0<\mu_a<\mu^\star<1$. The corollary names every suboptimal arm but gives no convention for the log odds when
$\mu_a=0$ or $\mu^\star=1$; this page assigns no finite value there. For $T<K$ this page counts only the first
$T$ pulls of the initialization. At $T=K$ there is no index round. If all arms tie, there is no suboptimal arm.

## Depends on

- [kl-UCB for bounded rewards](kl-ucb-for-bounded-rewards.md)
- [Binary Relative Entropy](../../../../../InformationTheory/entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/binary-relative-entropy-2.md)
- [Binary Relative Entropy Term](../../../../../InformationTheory/entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/binary-relative-entropy-term.md)
- [Stochastic k-armed bandit](../canonical-bandit-model/stochastic-bandit.md)
- [Mean of an arm](../canonical-bandit-model/mean.md)
- [Largest mean of a bandit](../canonical-bandit-model/max-mean.md)
- [Pull count of an arm](../canonical-bandit-model/pull-count.md)
- [History of a bandit interaction](../canonical-bandit-model/history.md)
- [Policy for a stochastic bandit](../canonical-bandit-model/policy.md)
- [Stochastic k-armed bandits: canonical history law](../stochastic-k-armed-bandits-canonical-history-law-and-regret.md)
- [Expected value of a random variable](../../../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)
- [Real logarithm](../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md)
- [Real square root](../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt.md)
- [Power series of the exponential function](../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-exponential-power-series.md)

## Proof depends on

For the non-strict optimal-index event and its sum over rounds:

- [Strict lower deviation under predictable sampling](strict-lower-deviation-for-predictable-sampling.md)
- [Continuity from above of a finite measure, real-valued form](../../../../../Probability/correlation-inequalities/harris-fkg-bk/harris-inequality/ih-tendsto-measure-real-i-inter.md)

For the upper tail at each fixed pull count and its sum beyond the cutoff:

- [Reward-stack model of a stochastic bandit](../reward-stack-model-of-a-stochastic-bandit.md)
- [Equality in law of the reward-stack and canonical bandit models](../equality-in-law-of-the-reward-stack-and-canonical-bandit-models.md)
- [Independence of the first entries of a stack](../i-indep-fun-stack-fin.md)
- [Convexity of the binary relative entropy](../../../../../InformationTheory/entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/convexity-of-the-binary-relative-entropy.md)
- [Moment generating function of a law on [0, 1] below that of the Bernoulli law](../../../../../Probability/concentration-inequalities/hoeffding-s-inequality/moment-generating-function-below-the-bernoulli-one.md)
- [Fixed-direction Chernoff bound](../../../../../Probability/large-deviations/cram-r-s-theorem/cramer-upper-bound.md)
- [Binary Pinsker inequality on the closed interval](../../../../../InformationTheory/information-inequalities/binary-pinsker-of-mem-icc.md)
- [Gaussian integral](../../../../../Analysis/real-functions/integration/elementary-derivatives-and-integrals/integrable-and-integral-gaussian.md)

For comparing each sum with an integral:

- [Riemann sums of an antitone function on a uniform mesh](../../../../../Analysis/sequences-and-series/convergence/convergence-tests/sum-integral-comparisons/sum-mul-le-integral-le-sum-mul-of-antito.md)

## Informally uses

- [Two-sum bound for generic KL-UCB](two-sum-bound-for-kl-ucb.md)

## Related topics

- [Regret of a bandit policy](../canonical-bandit-model/regret.md)
- [Regret decomposition for stochastic bandits](../regret-decomposition-for-stochastic-bandits.md)

## Expansion

Adapt the counting argument of (10) to bounded rewards, comparing Bernoulli laws of the given means, not the
reward laws themselves. For $T\ge K$ use the comparison level $\mu^\star$ and cutoff $n_0=\lceil f(T)/D\rceil$.
The two proof obligations below remain separate. The appendix locators use the pagination of arXiv:1210.1136v3.

**Sum over rounds** (Appendix A.1, pp. 1–3, Lemma 2; see also (13) in the reprint). For an optimal arm
$a^\star$, handle $U_{a^\star}(t)\le\mu^\star$, including equality. Pass from strict deviations at levels
increasing to $f(t)$ to the event with $\widehat\mu_{a^\star}(t)<\mu^\star$ and
$N_{a^\star}(t)d(\widehat\mu_{a^\star}(t),\mu^\star)\ge f(t)$. Sum the resulting bounds, treating $t=2$
separately when present. The target is

$$
\sum_{t=K}^{T-1}\mathbb P\{U_{a^\star}(t)\le\mu^\star\}\le 4e\log\log T+4.
$$

**Sum over pull counts** (Appendix A.2, pp. 3–7, including Lemma 3). Write $\bar X_{a,n}$ for the mean of the
first $n$ entries of arm $a$'s stack. For $x\ge n_0$ take the threshold $r_x\in[\mu_a,\mu^\star)$ solving
$d(r_x,\mu^\star)=f(T)/x$. For each integer $n>n_0$, reduce the event that a mean above $\mu^\star$ is
feasible to the upper tail at $r_n$. Establish the Chernoff estimate and then the sum-to-integral bound:

$$
\begin{aligned}
\sum_{n>n_0}\mathbb P\{\bar X_{a,n}\ge r_n\}
 &\le \sum_{n>n_0} e^{-n d(r_n,\mu_a)}
 \le \int_{n_0}^{\infty}e^{-x d(r_x,\mu_a)}\,dx\\
 &\le \frac{\sqrt{2\pi}\,L}{D^{3/2}}\sqrt{f(T)}+\frac{2L^2}{D^2}.
\end{aligned}
$$

Combine the two estimates with the counting term $f(T)/D+2$ (Appendix A.3, p. 8), using the exploration
function and variance bound $1/4$ in §6.1 of the published paper.

## Sources

- O. Cappé, A. Garivier, O.-A. Maillard, R. Munos and G. Stoltz, *Kullback–Leibler upper confidence bounds for optimal sequential allocation*, *The Annals of Statistics* 41(3) (2013), 1516–1541, [arXiv:1210.1136v4](https://arxiv.org/pdf/1210.1136v4) (reprint pagination), §§2–2.1, pp. 5–6 (model, expectation and regret), §4, Example 1 and boundary conventions, p. 12, §4.1, (12) and Algorithm 2, p. 13 (index), and §6.1, Lemma 1 and Corollary 1, pp. 16–17 (bounded rewards and constants). The counting argument is §3.1, (5)–(10), pp. 9–10; §4.2, Theorem 1 and (13), p. 14, concern exponential families. The two displays in the expansion are proof targets for the bounded case, not further statements of Corollary 1.
- A. Garivier and O. Cappé, [*The KL-UCB Algorithm for Bounded Stochastic Bandits and Beyond*](https://proceedings.mlr.press/v19/garivier11a/garivier11a.pdf), COLT 2011, PMLR 19, 359–376, §2, pp. 362–363, for the divergence conventions and the notation $c$ for the coefficient of $\log\log t$. Here $c=3$, with the time argument of the 2013 paper, not the round about to be played as in the 2011 Algorithm 1. For the proof inputs see §6, pp. 371–372 (Lemma 8, the threshold and exponential estimate for a fixed pull count, with a different cutoff), and Appendix A, Lemma 9 and Theorem 10, pp. 374–376 (Bernoulli comparison and strict lower deviation).
- O. Cappé, A. Garivier, O.-A. Maillard, R. Munos and G. Stoltz, *Kullback–Leibler upper confidence bounds for optimal sequential allocation*, [arXiv:1210.1136v3](https://arxiv.org/pdf/1210.1136v3), Appendix A, §§A.1–A.3, separately numbered pp. 1–8. This earlier manuscript is cited only to locate the steps in the expansion; the bound is from the published reprint.
