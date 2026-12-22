# The Exp3.P algorithm

Let $K \ge 1$ be a number of arms, $T \ge 1$ a horizon, and let $\alpha > 0$ and $\gamma \in (0, 1]$ be real parameters.
Exp3.P is the [policy](policy.md) for the $K$-armed [oblivious adversarial bandit](../oblivious-adversarial-bandits.md)
with horizon $T$, whose rewards lie in $[0, 1]$, that keeps a weight $w_i(t) > 0$ for each arm $i \in \{1, \dots, K\}$,
starting from

$$
w_i(1) = \exp\Big(\frac{\alpha\gamma}{3}\sqrt{\frac{T}{K}}\Big),
$$

and in each round $t = 1, 2, \dots$:

1. sets, for each arm $i$,

    $$
    p_i(t) = (1 - \gamma)\frac{w_i(t)}{\sum_{j=1}^K w_j(t)} + \frac{\gamma}{K};
    $$

2. chooses the arm $i_t$ at random according to the distribution $p_1(t), \dots, p_K(t)$;
3. receives the reward $x_{i_t}(t) \in [0, 1]$ of that arm only;
4. sets, for each arm $j$,

    $$
    \hat x_j(t) = \begin{cases} x_j(t)/p_j(t) & \text{if } j = i_t, \\ 0 & \text{otherwise,} \end{cases}
    \qquad
    w_j(t + 1) = w_j(t)\exp\Big(\frac{\gamma}{3K}\Big(\hat x_j(t) + \frac{\alpha}{p_j(t)\sqrt{KT}}\Big)\Big).
    $$

The weights and the probabilities $p_i(t)$ are functions of the history
$(i_1, x_{i_1}(1), \dots, i_{t-1}, x_{i_{t-1}}(t-1))$ of the arms chosen and the rewards observed before round $t$, and
$p_i(t) \ge \gamma/K > 0$, so $\hat x_j(t)$ is well defined. Exp3.P is the policy that, in round $t$ and at that
history, chooses arm $i$ with probability $p_i(t)$. The source runs these steps for the rounds $t \le T$; after round $T$
the policy goes on with the same steps and the same parameters, so that it chooses an arm in every round. Here $\exp$ is the
[exponential function](../../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-exponential-power-series.md) and $\sqrt{\cdot}$ the
[real square root](../../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt.md).

## Depends on

- [Power series of the exponential function](../../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-exponential-power-series.md)
- [Oblivious adversarial bandits](../oblivious-adversarial-bandits.md)
- [Policy for an oblivious adversarial bandit](policy.md)
- [History of play on a reward table](history.md)
- [Real square root](../../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt.md)

## Proof depends on

None.

## Sources

- P. Auer, N. Cesa-Bianchi, Y. Freund and R. E. Schapire, "The Nonstochastic Multiarmed Bandit Problem", SIAM Journal on Computing 32(1) (2002), 48–77, Section 2 (the model: an assignment of rewards, a sequence of reward vectors $x(t) = (x_1(t), \dots, x_K(t))$ with $x_i(t) \in [0, 1]$, pp. 51–52) and Section 6, Figure 3 (algorithm Exp3.P, whose parameters are real numbers $\alpha > 0$ and $\gamma \in (0, 1]$, p. 59). The version read is the published text. <https://doi.org/10.1137/S0097539701398375>
