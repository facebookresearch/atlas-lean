# Epoch-greedy contextual bandits

The epoch-greedy algorithm alternates single exploration rounds with exploitation of an empirical risk minimizer and, for a finite policy class with at least two policies, achieves regret of order T^{2/3} (K ln |H|)^{1/3} using only a supervised-learning oracle.

**Theorem (epoch-greedy).** Let contexts and reward vectors $(x_t, r_t) \in \mathcal{X} \times [0, 1]^K$ be i.i.d. from an unknown distribution, and let $\mathcal{H}$ be a finite class of policies $h : \mathcal{X} \to \{1, \dots, K\}$ with $|\mathcal{H}| \ge 2$ and expected reward $R(h) = \mathbb{E}[r_{h(x)}]$. Epoch-greedy runs epochs $\ell = 1, 2, \dots$; in epoch $\ell$ it plays one uniformly random arm $a_\ell$ on a fresh context $x_\ell$, adds $(x_\ell, a_\ell, r_{\ell, a_\ell})$ to its exploration sample $W_\ell$, computes

$$
\hat h_\ell = \operatorname*{arg\,max}_{h \in \mathcal{H}} \sum_{(x, a, r) \in W_\ell} r \, \mathbf{1}\{ h(x) = a \} ,
$$

and plays $\hat h_\ell$ for $s_\ell$ exploitation rounds. Let $\mu_\ell$ be the expected per-round regret of $\hat h_\ell$ after $\ell$ exploration samples. For any schedule $(s_\ell)$ and any $T, L, (n_\ell)$ with $T \le L + \sum_{\ell=1}^{L} n_\ell$, the expected regret against $\max_{h \in \mathcal{H}} R(h)$ is at most

$$
L + \sum_{\ell=1}^{L} \mu_\ell \, s_\ell + T \sum_{\ell=1}^{L} \Pr[ s_\ell < n_\ell ] .
$$

There are universal constants $c, c' > 0$ such that with the deterministic schedule $s_\ell = \bigl\lfloor c \sqrt{\ell / (K \ln |\mathcal{H}|)} \bigr\rfloor$, which needs no knowledge of $T$, one has $\mu_\ell s_\ell \le 1$, and for every $T \ge 1$ the expected regret is at most $2 L_T$, where $L_T$ is the least $L$ with $L + \sum_{\ell \le L} s_\ell \ge T$, and

$$
L_T \le 1 + c' \, T^{2/3} (K \ln |\mathcal{H}|)^{1/3} .
$$

Every run has at least one exploration round, of expected regret up to $1 - 1/K$, so a bound vanishing with $\ln |\mathcal{H}|$ is impossible; this is why $|\mathcal{H}| \ge 2$ is assumed.

## Expansion

Uniform exploration makes $K r \mathbf{1}\{h(x) = a\}$ an unbiased estimate of $R(h)$ with second moment at most $K$, so Bernstein's inequality and a union bound give $\mu_\ell \le c^{-1} \sqrt{K \ln |\mathcal{H}| / \ell}$. The regret splits into exploration cost, one per epoch, and exploitation cost $\sum_\ell s_\ell \mu_\ell \le L$; the schedule balances them, and counting the epochs needed to cover $T$ rounds gives $L_T$, the $+1$ accounting for small $T$. Pages needed: the unbiased importance-weighted reward estimator, the uniform deviation bound over a finite policy class, the regret decomposition by epochs, and the epoch count.

## Depends on

- [Contextual bandits with online regression oracles](../contextual-bandit-regression-oracle.md)

## Proof depends on

- [Contextual bandits with online regression oracles](../contextual-bandit-regression-oracle.md)

## Sources

- J. Langford and T. Zhang, *The epoch-greedy algorithm for multi-armed bandits with side information*, Advances in Neural Information Processing Systems 20 (NeurIPS 2007), 817-824, 2007, Theorem 3.1 and Section 4.1. [proceedings.neurips.cc](https://proceedings.neurips.cc/paper/2007/hash/4b04a686b0ad13dce35fa99fa4161c65-Abstract.html)
