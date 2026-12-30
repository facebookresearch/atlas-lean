# Sum of optimal-arm index underestimation probabilities

Consider a stochastic bandit with $K\ge2$ arms and rewards in $[0,1]$. Let $a^\star$ be any optimal arm, and suppose its mean $q$ lies in $(0,1)$. Run kl-UCB with binary relative entropy and exploration function $f(t)=\log t+3\log\log t$ at integers $t\ge3$, with $f(1)=f(2)=f(3)$. Let $U_{a^\star}(t)$ denote the optimal arm's index computed after round $t\ge K$. For every integer $T\ge\max\{K,3\}$,

$$
\sum_{t=K}^{T-1}\mathbb P\{U_{a^\star}(t)\le q\}\le4e\log\log T+4.
$$

The sum is zero if $T=K$. Here $\log$ is the natural logarithm, $e$ is its base, and the probabilities include any policy randomization.

## Depends on

- [Stochastic k-armed bandit](../canonical-bandit-model/stochastic-bandit.md)
- [Mean of an arm](../canonical-bandit-model/mean.md)
- [Largest mean of a bandit](../canonical-bandit-model/max-mean.md)
- [kl-UCB for bounded rewards](kl-ucb-for-bounded-rewards.md)
- [Real logarithm](../../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md)

## Proof depends on

- [Binary relative entropy lower deviation at a random sample count](bernoulli-kl-lower-deviation-at-random-count.md)
- [Binary relative entropy](../../../../../../InformationTheory/entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/binary-relative-entropy-2.md)
- [Stochastic k-armed bandits: canonical history law](../stochastic-k-armed-bandits-canonical-history-law-and-regret.md)
- [Pull count of an arm](../canonical-bandit-model/pull-count.md)

## Remarks

Let $N$ and $x$ be the optimal arm's pull count and empirical mean after round $t$. The event $U_{a^\star}(t)\le q$ implies $x<q$ and $N d_{\mathrm{BER}}(x,q)\ge f(t)$: otherwise either the empirical mean itself is above $q$ or a candidate just above $q$ is feasible by continuity. For $t\ge4$, apply the random-count bound with $\varepsilon=f(t)>1$. Its right-hand side is at most $4e/(t\log t)$, since $f(t)\log t+1\le4(\log t)^2$ by $\log y\le y-1$ at $y=\log t$. Sum by comparison with the integral of $1/(s\log s)$ starting at $s=3$, and bound the possible terms at rounds 2 and 3 by one each. This gives the stated, slightly relaxed bound.

## Sources

- O. Cappé, A. Garivier, O.-A. Maillard, R. Munos and G. Stoltz, “Kullback–Leibler upper confidence bounds for optimal sequential allocation,” *The Annals of Statistics* 41(3) (2013), 1516–1541, <https://arxiv.org/pdf/1210.1136v4>: reprint Section 3.1, equation (10), p. 10, for the underestimation sum; Section 4.1, equation (12), p. 13, for the index; Section 4.2, equation (13), p. 14, for the deviation bound; Section 6.1, Lemma 1 and Corollary 1, p. 17, for its bounded-reward application. The displayed sum bound follows by summing the deviation estimate as above.
