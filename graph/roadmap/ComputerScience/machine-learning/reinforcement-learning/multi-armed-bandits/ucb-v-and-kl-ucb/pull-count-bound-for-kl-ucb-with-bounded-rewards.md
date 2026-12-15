# Pull-count bound for kl-UCB with bounded rewards

Consider a bandit problem with $K \ge 2$ arms whose rewards are bounded in $[0, 1]$: arm $a$ has a reward distribution over
$[0, 1]$ with mean $\mu_a$, and $\mu^\star = \max_a \mu_a$. Run [kl-UCB with the divergence $d_{\mathrm{BER}}$](kl-ucb-for-bounded-rewards.md)
with $f(t) = \log(t) + 3 \log\log(t)$ for $t \ge 3$ and $f(1) = f(2) = f(3)$, and let $N_a(T)$ be the number of times arm
$a$ is pulled in the rounds $1, \dots, T$. Suppose that $\mu^\star < 1$. Then for every suboptimal arm $a$ with
$\mu_a > 0$ and every horizon $T \ge \max\{K, 3\}$,

$$
\begin{aligned}
\mathbb{E}[N_a(T)] \le{} & \frac{\log(T)}{d_{\mathrm{BER}}(\mu_a, \mu^\star)}
  + \frac{\sqrt{2\pi}\, \log\big(\mu^\star(1 - \mu_a)/(\mu_a(1 - \mu^\star))\big)}{\big(d_{\mathrm{BER}}(\mu_a, \mu^\star)\big)^{3/2}}
    \sqrt{\log(T) + 3 \log(\log(T))} \\
& + \Big(4e + \frac{3}{d_{\mathrm{BER}}(\mu_a, \mu^\star)}\Big) \log(\log(T))
  + \frac{2 \big(\log\big(\mu^\star(1 - \mu_a)/(\mu_a(1 - \mu^\star))\big)\big)^2}{\big(d_{\mathrm{BER}}(\mu_a, \mu^\star)\big)^2} + 6.
\end{aligned}
$$

## Depends on

- [kl-UCB for bounded rewards](kl-ucb-for-bounded-rewards.md)
- [Binary relative entropy](../../../../../InformationTheory/entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/binary-relative-entropy-2.md)
- [Stochastic k-armed bandit](../canonical-bandit-model/stochastic-bandit.md)
- [Mean of an arm](../canonical-bandit-model/mean.md)
- [Largest mean of a bandit](../canonical-bandit-model/max-mean.md)
- [Pull count of an arm](../canonical-bandit-model/pull-count.md)
- [Stochastic k-armed bandits: canonical history law](../stochastic-k-armed-bandits-canonical-history-law-and-regret.md)
- [Real logarithm](../../../../../Analysis/special-functions/elementary-transcendental-functions/real-logarithm/log.md)
- [Real square root](../../../../../Analysis/special-functions/elementary-transcendental-functions/real-square-root/sqrt.md)

## Proof depends on

None. The source obtains the bound from its Theorem 1, for one-parameter exponential families, whose proof is in its
supplemental article, through its Lemma 1, which bounds the moment-generating function of a distribution over $[0, 1]$ by
that of the Bernoulli distribution with the same mean (Section 6.1, p. 17).

## Sources

- O. Cappé, A. Garivier, O.-A. Maillard, R. Munos and G. Stoltz, "Kullback–Leibler upper confidence bounds for optimal sequential allocation", *The Annals of Statistics* 41(3) (2013), 1516–1541; the version read is arXiv:1210.1136v4, the journal's text with its own pagination, whose pages are used here, <https://arxiv.org/abs/1210.1136v4>: Section 2, the arms and $N_a(T)$ (pp. 5–6), and Section 6.1, Lemma 1 and Corollary 1 (p. 17). Corollary 1 is stated for every suboptimal arm; its bound has the logarithm of $\mu^\star(1 - \mu_a)/(\mu_a(1 - \mu^\star))$, which is finite when $\mu_a > 0$ and $\mu^\star < 1$, as here. Corollary 1 states $T \ge 3$; the horizon of Algorithm 2 is at least $K$, since it first pulls each arm once (p. 13), so the bound is stated for $T \ge \max\{K, 3\}$.
