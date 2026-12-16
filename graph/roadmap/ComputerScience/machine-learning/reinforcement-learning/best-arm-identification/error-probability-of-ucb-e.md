# Error probability of UCB-E

Let $K \ge 2$ and $n > K$, and consider $K$ arms with rewards in $[0, 1]$, i.i.d. for each arm and independent across
arms, as for [UCB-E](ucb-e.md). Let $\mu_1, \dots, \mu_K$ be the means of the arms, and assume that they have a unique
largest one, attained by the arm $i^*$. Let $H_1 = \sum_{i=1}^K \Delta_i^{-2}$ be the
[inverse-squared-gap complexity](inverse-squared-gap-complexity.md), with $\Delta_i = \mu_{i^*} - \mu_i$ for $i \ne i^*$
and $\Delta_{i^*} = \min_{i \ne i^*} \Delta_i$. If

$$
0 < a \le \frac{25}{36} \cdot \frac{n - K}{H_1},
$$

then UCB-E run for $n$ rounds with exploration parameter $a$, whatever rule it uses among tied arms, recommends an arm
$J_n$ with

$$
\mathbb{P}(J_n \ne i^*) \le 2 n K \exp\Big(-\frac{2a}{25}\Big).
$$

In particular, with $a = \frac{25}{36} \cdot \frac{n - K}{H_1}$,

$$
\mathbb{P}(J_n \ne i^*) \le 2 n K \exp\Big(-\frac{n - K}{18 H_1}\Big).
$$

## Depends on

- [UCB-E](ucb-e.md)
- [Inverse-squared-gap complexity of best-arm identification](inverse-squared-gap-complexity.md)
- [Reward-stack model of a stochastic bandit](../multi-armed-bandits/reward-stack-model-of-a-stochastic-bandit.md)
- [Mean of an arm](../multi-armed-bandits/canonical-bandit-model/mean.md)
- [Largest mean of a bandit](../multi-armed-bandits/canonical-bandit-model/max-mean.md)
- [Power series of the exponential function](../../../../Analysis/special-functions/elementary-transcendental-functions/real-exponential-power-series.md)

## Proof depends on

- [Two-sided Hoeffding inequality for averages of bounded variables](../../../../Probability/concentration-inequalities/hoeffding-s-inequality/measure-real-abs-avg-sub-ge-le.md)

The source works on the event that, for every arm $i$ and every $s \le n$, the mean of the first $s$ rewards of arm $i$
is within $\frac{1}{5} \sqrt{a/s}$ of $\mu_i$, whose probability is at least $1 - 2nK e^{-2a/25}$ by a union bound
over the arms and the counts together with Hoeffding's inequality. On it, an induction over the rounds bounds the pull count of every suboptimal arm from
above and below, and the recommendation is then $i^*$ (Section 6.2, pp. 10–11).

## Sources

- J.-Y. Audibert, S. Bubeck and R. Munos, "Best arm identification in multi-armed bandits", in *COLT 2010, the 23rd Conference on Learning Theory*, Haifa, 2010; the version read is the authors' copy, whose pages are used here, <http://sbubeck.com/COLT10_ABM.pdf>: Section 2, the rewards in $[0, 1]$, the unique optimal arm, the gaps and the probability of error $e_n = \mathbb{P}(J_n \ne i^*)$ (p. 2), and Section 3, Theorem 1 (p. 4), with its proof in Section 6.2 (pp. 10–11). Figure 2 of the source fixes no rule among tied arms (p. 4), and its Theorem 1 is stated for UCB-E as defined there. The page takes $n > K$, which the condition $a > 0$ of Theorem 1 forces.
