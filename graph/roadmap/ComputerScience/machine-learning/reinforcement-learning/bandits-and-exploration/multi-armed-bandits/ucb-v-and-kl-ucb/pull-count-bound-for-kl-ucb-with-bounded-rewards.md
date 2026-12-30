# Pull-count bound for kl-UCB with bounded rewards

Consider a stochastic bandit with $K\ge 2$ arms. Each arm $b$ has a reward distribution supported on $[0,1]$ with mean $\mu_b$, and $\mu^\star=\max_b\mu_b$. Run kl-UCB with the binary relative entropy $d_{\mathrm{BER}}$, pulling each arm once before selecting an arm of maximal index in each subsequent round. Use $f(t)=\log t+3\log\log t$ for integers $t\ge 3$ and $f(1)=f(2)=f(3)$, where $\log$ is the natural logarithm. Let $N_a(T)$ count the pulls of arm $a$ in rounds $1,\ldots,T$.

Suppose $\mu^\star<1$. For every suboptimal arm $a$ with $0<\mu_a<\mu^\star$, put

$$
D=d_{\mathrm{BER}}(\mu_a,\mu^\star),\qquad L=\log\frac{\mu^\star(1-\mu_a)}{\mu_a(1-\mu^\star)}.
$$

Both $D$ and $L$ are positive. For every integer horizon $T\ge\max\{K,3\}$,

$$
\mathbb E[N_a(T)]\le \frac{\log T}{D}+\frac{\sqrt{2\pi}\,L}{D^{3/2}}\sqrt{\log T+3\log\log T}+\left(4e+\frac{3}{D}\right)\log\log T+\frac{2L^2}{D^2}+6,
$$

where $e$ is the base of the natural logarithm. The expectation is over the rewards and any randomness in tie-breaking. The reward distributions need not be Bernoulli.

## Depends on

- [Stochastic k-armed bandit](../canonical-bandit-model/stochastic-bandit.md)
- [Mean of an arm](../canonical-bandit-model/mean.md)
- [Largest mean of a bandit](../canonical-bandit-model/max-mean.md)
- [Pull count of an arm](../canonical-bandit-model/pull-count.md)
- [kl-UCB for bounded rewards](kl-ucb-for-bounded-rewards.md)
- [Binary relative entropy](../../../../../../InformationTheory/entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/binary-relative-entropy-2.md)
- [Real logarithm](../../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md)
- [Real square root](../../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt.md)

## Proof depends on

- [Pull-count decomposition for bounded-reward kl-UCB](kl-ucb-pull-count-decomposition.md)
- [Sum of optimal-arm index underestimation probabilities](kl-ucb-optimal-index-underestimation-sum.md)
- [Fixed-sample remainder for a suboptimal kl-UCB arm](kl-ucb-suboptimal-arm-remainder.md)

## Remarks

Use the decomposition with cutoff $\lceil f(T)/D\rceil$. Initialization and the ceiling contribute at most $f(T)/D+2$ together. The two remainder bounds then give the displayed inequality after expanding $f(T)/D$. The interior-mean hypotheses keep the displayed log ratio finite, and $T\ge K$ ensures initialization has finished.

## Sources

- O. Cappé, A. Garivier, O.-A. Maillard, R. Munos and G. Stoltz, “Kullback–Leibler upper confidence bounds for optimal sequential allocation,” *The Annals of Statistics* 41(3) (2013), 1516–1541, <https://arxiv.org/pdf/1210.1136v4>: reprint Section 2.1, pp. 5–6, for arm means and pull counts; Section 4.1, Algorithm 2, p. 13, for initialization and index selection; Section 6.1, Corollary 1, p. 17, for the bound.
