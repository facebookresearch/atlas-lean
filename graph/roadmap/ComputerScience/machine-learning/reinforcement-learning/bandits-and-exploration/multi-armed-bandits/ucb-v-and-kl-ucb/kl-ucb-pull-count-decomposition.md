# Pull-count decomposition for bounded-reward kl-UCB

Consider a stochastic bandit with $K\ge2$ arms and rewards in $[0,1]$. For each arm $b$, represent its successive rewards by an independent sequence with that arm's reward law, revealing the next reward from the sequence whenever the arm is pulled. Write $\widehat\mu_{b,n}$ for the mean of the first $n\ge1$ rewards in that sequence, whether or not all $n$ rewards have been revealed. Run kl-UCB with binary relative entropy $d_{\mathrm{BER}}$ and a positive nondecreasing exploration function $f$ on the positive integers. Write $U_b(t)$ for the index computed after round $t\ge K$ and $N_b(T)$ for the pull count through round $T$.

Choose an optimal arm $a^\star$ with mean $q\in(0,1)$ and a suboptimal arm $a$. For every integer horizon $T\ge K$ and every integer cutoff $m\ge0$,

$$
\mathbb E[N_a(T)]\le 1+m+\sum_{t=K}^{T-1}\mathbb P\{U_{a^\star}(t)\le q\}+\sum_{n=m+1}^\infty\mathbb P\bigl\{\widehat\mu_{a,n}\ge q\ \text{or}\ n d_{\mathrm{BER}}(\widehat\mu_{a,n},q)\le f(T)\bigr\}.
$$

Probabilities and expectations are taken under the bandit interaction law, including any randomized tie-breaking. The sum over rounds is zero if $T=K$; the nonnegative infinite sum is allowed to be infinite.

## Depends on

- [Stochastic k-armed bandit](../canonical-bandit-model/stochastic-bandit.md)
- [Mean of an arm](../canonical-bandit-model/mean.md)
- [Largest mean of a bandit](../canonical-bandit-model/max-mean.md)
- [Pull count of an arm](../canonical-bandit-model/pull-count.md)
- [kl-UCB for bounded rewards](kl-ucb-for-bounded-rewards.md)
- [Binary relative entropy](../../../../../../InformationTheory/entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/binary-relative-entropy-2.md)

## Proof depends on

- [Stochastic k-armed bandits: canonical history law](../stochastic-k-armed-bandits-canonical-history-law-and-regret.md)

## Remarks

When the policy pulls $a$ after round $t$ and $U_{a^\star}(t)>q$, maximality gives $U_a(t)>q$. If the current empirical mean of $a$ is below $q$, feasibility of some candidate above $q$ and monotonicity of binary relative entropy in the candidate mean above the empirical mean give the divergence inequality in the final sum. The radius may be enlarged by replacing $f(t)$ with $f(T)$. At successive pulls of $a$ after initialization the pre-pull counts are distinct, so each fixed-sample event contributes at most once. Charge one pull for initialization and bound the first $m$ event probabilities by one.

## Sources

- O. Cappé, A. Garivier, O.-A. Maillard, R. Munos and G. Stoltz, “Kullback–Leibler upper confidence bounds for optimal sequential allocation,” *The Annals of Statistics* 41(3) (2013), 1516–1541, <https://arxiv.org/pdf/1210.1136v4>: reprint Section 2.2, pp. 6–7, for local pull counts; Section 3.1, equations (5), (8)–(10), pp. 9–10, for the decomposition and cutoff argument; Section 4.1, equation (12) and Algorithm 2, p. 13, for the index. The displayed version applies the argument to the binary-relative-entropy index with a free cutoff.
