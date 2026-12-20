# The Exp4 algorithm

Let $K \ge 1$ be a number of arms, $N \ge 1$ a number of experts and $\gamma \in (0, 1]$ a real parameter. Each expert
$i \in \{1, \dots, N\}$ is an infinite sequence $\xi^i(1), \xi^i(2), \dots$ of probability vectors
$\xi^i(t) = (\xi^i_1(t), \dots, \xi^i_K(t)) \in [0, 1]^K$, $\sum_{j=1}^K \xi^i_j(t) = 1$, where $\xi^i_j(t)$ is the
probability it recommends for playing arm $j$ in round $t$; the experts are given with the rewards, before play, and
the player receives $\xi^1(t), \dots, \xi^N(t)$ before choosing its arm in round $t$. Exp4 is the
[policy](policy.md) for the $K$-armed [oblivious adversarial bandit](../oblivious-adversarial-bandits.md), whose
rewards lie in $[0, 1]$, that keeps a weight $w_i(t) > 0$ for each expert, starting from $w_i(1) = 1$, and in each
round $t = 1, 2, \dots$:

1. gets the advice vectors $\xi^1(t), \dots, \xi^N(t)$;
2. sets $W_t = \sum_{i=1}^N w_i(t)$ and, for each arm $j$,

    $$
    p_j(t) = (1 - \gamma)\sum_{i=1}^N \frac{w_i(t)\,\xi^i_j(t)}{W_t} + \frac{\gamma}{K};
    $$

3. chooses the arm $i_t$ at random according to the probabilities $p_1(t), \dots, p_K(t)$;
4. receives the reward $x_{i_t}(t) \in [0, 1]$ of that arm only;
5. sets, for each arm $j$,

    $$
    \hat x_j(t) = \begin{cases} x_j(t)/p_j(t) & \text{if } j = i_t, \\ 0 & \text{otherwise;} \end{cases}
    $$

6. sets, for each expert $i$,

    $$
    \hat y_i(t) = \xi^i(t) \cdot \hat x(t) = \sum_{j=1}^K \xi^i_j(t)\,\hat x_j(t),
    \qquad
    w_i(t + 1) = w_i(t)\exp\big(\gamma\,\hat y_i(t)/K\big).
    $$

The weights and the probabilities $p_j(t)$ are functions of the history
$(i_1, x_{i_1}(1), \dots, i_{t-1}, x_{i_{t-1}}(t-1))$ of the arms chosen and the rewards observed before round $t$, and
$p_j(t) \ge \gamma/K > 0$, so $\hat x_j(t)$ is well defined. Exp4 is the policy that, in round $t$ and at that
history, chooses arm $j$ with probability $p_j(t)$. Here $\exp$ is the
[exponential function](../../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-exponential-power-series.md).

## Depends on

- [Power series of the exponential function](../../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-exponential-power-series.md)
- [Oblivious adversarial bandits](../oblivious-adversarial-bandits.md)
- [Policy for an oblivious adversarial bandit](policy.md)
- [History of play on a reward table](history.md)

## Proof depends on

None.

## Sources

- P. Auer, N. Cesa-Bianchi, Y. Freund and R. E. Schapire, "The Nonstochastic Multiarmed Bandit Problem", SIAM Journal on Computing 32(1) (2002), 48–77, Section 2 (the model, pp. 51–52), Section 7 (an expert as an infinite sequence of probability vectors, p. 65) and Figure 5 (algorithm Exp4, whose parameter is a real number $\gamma \in (0, 1]$, p. 66). The version read is the published text. <https://doi.org/10.1137/S0097539701398375>
