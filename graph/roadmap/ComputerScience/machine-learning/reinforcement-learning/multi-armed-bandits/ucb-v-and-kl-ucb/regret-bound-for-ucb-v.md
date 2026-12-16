# Regret bound for UCB-V

Let $K > 2$ arms have rewards almost surely in $[0, b]$, for some $b > 0$, i.i.d. for each arm and independent across arms,
as in [UCB-V](ucb-v.md). Let $\mu_k$ and $\sigma_k^2$ be the mean and the variance of the rewards of arm $k$,
$\mu^* = \max_k \mu_k$, $\Delta_k = \mu^* - \mu_k$, and let $R_n = \sum_{k=1}^K T_k(n) \Delta_k$ be the (cumulative)
pseudo-regret of the first $n$ plays, where $T_k(n)$ is the number of times arm $k$ is chosen during the first $n$ plays.
Its expectation equals the [regret](../canonical-bandit-model/regret.md) of the policy.

Run UCB-V with $c = 1$ and the exploration function $E_{s,t} = \zeta \log t$, for some $\zeta > 1$. Then some constant
$c_\zeta$, depending on $\zeta$ alone, satisfies, for every $n \ge 2$,

$$
\mathbb{E}[R_n] \le c_\zeta \Big(\sum_{k : \Delta_k > 0} \Big(\frac{\sigma_k^2}{\Delta_k} + 2b\Big)\Big) \log n.
$$

## Depends on

- [UCB-V](ucb-v.md)
- [Stochastic k-armed bandit](../canonical-bandit-model/stochastic-bandit.md)
- [Mean of an arm](../canonical-bandit-model/mean.md)
- [Largest mean of a bandit](../canonical-bandit-model/max-mean.md)
- [Pull count of an arm](../canonical-bandit-model/pull-count.md)
- [Regret of a bandit policy](../canonical-bandit-model/regret.md)
- [Real logarithm](../../../../../Analysis/special-functions/elementary-transcendental-functions/real-logarithm/log.md)

## Proof depends on

- [Bernstein's inequality](../../../../../Probability/concentration-inequalities/sub-exponential-variables-and-bernstein-s-inequa/bernstein-inequality.md)
- [Empirical Bernstein bound for bounded variables](../../../../../Probability/concentration-inequalities/sub-exponential-variables-and-bernstein-s-inequa/empirical-bernstein-bound-for-bounded-variables.md)
- [Regret decomposition for stochastic bandits](../regret-decomposition-for-stochastic-bandits.md)

The equality of the expected pseudo-regret and the regret is the regret decomposition (the source's Eq. (5)). The
source proves the bound from its Theorem 3, which bounds the expected pull counts of the suboptimal arms through
its Theorem 2, its Lemma 1, through Bernstein's inequality, and the uniform deviation bound (9) of its Theorem 1,
the empirical Bernstein bound (Theorem 3 and its proof, pp. 11–13, and the proof of Theorem 4, pp. 13–14).

## Sources

- J.-Y. Audibert, R. Munos and Cs. Szepesvári, "Exploration–exploitation tradeoff using variance estimates in multi-armed bandits", *Theoretical Computer Science* 410(19) (2009), 1876–1902; the version read is the authors' copy, whose numbering and pages are used here, <https://imagine.enpc.fr/publications/papers/TCS08.pdf>: the variances $\sigma_k^2$ (p. 4), the pseudo-regret and Eq. (5), which equates its expectation with the expected regret (p. 5), and Theorem 4 (p. 13). Theorem 4 also states that for $\zeta = 1.2$ the bound holds with $c_\zeta = 10$; this page leaves that out, since the source's proof of it (pp. 13–14) does not hold: it bounds the third and fourth terms of its (14) by about $0.21$ and $0.07$ times $(\sigma_k^2/\Delta_k^2 + 2b/\Delta_k) \log n$, while the first factor is about $2.16$ and the second exceeds $0.07$, being about $14$ at $n = 1000$ for $\sigma_k = 0$ and $\Delta_k = b$.
