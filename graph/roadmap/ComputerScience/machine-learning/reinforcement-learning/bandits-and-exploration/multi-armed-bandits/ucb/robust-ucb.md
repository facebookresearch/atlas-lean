# The Robust UCB policy

Let $K \ge 1$ be a number of arms, let $\varepsilon \in (0, 1]$, let $c > 0$ and $v > 0$ be constants and let
$\hat\mu$ be a mean estimator, a family of measurable functions $\hat\mu(s, \delta) : \mathbb{R}^s \to \mathbb{R}$ for
$s \ge 1$ and $\delta \in (0, 1)$, as in the
[robust confidence bound for a mean estimator](robust-confidence-bound-for-a-mean-estimator.md). For a
[history](../canonical-bandit-model/history.md) $(a_1, x_1, \dots, a_{t-1}, x_{t-1})$ of $t - 1$ rounds of a
$K$-armed bandit, $t \ge 1$, let $T_i(t - 1)$ be the [pull count](../canonical-bandit-model/pull-count.md) of arm
$i$ in it. For $1 \le s \le T_i(t - 1)$, let $X_{i,1}, \dots, X_{i,s}$ be the first $s$ rewards received from
arm $i$, the $x_u$ of the first $s$ rounds $u$ with $a_u = i$, in order, and let
$\hat\mu_{i,s,t} = \hat\mu(s, t^{-2})(X_{i,1}, \dots, X_{i,s})$ be the estimate based on them; as $s \le t - 1$,
$t \ge 2$ and $t^{-2} \in (0, 1)$. The index of arm $i$ is

$$
B_{i,s,t} = \hat\mu_{i,s,t} + v^{1/(1+\varepsilon)}\Big(\frac{c\log t^2}{s}\Big)^{\varepsilon/(1+\varepsilon)}
\quad \text{for } s \ge 1,
\qquad B_{i,0,t} = +\infty,
$$

where $\log$ is the
[real logarithm](../../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md)
and $y^{a}$, for $y \ge 0$, the
[real power](../../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow.md).
Robust UCB draws at time $t$ an arm maximizing $B_{i,T_i(t-1),t}$. A
[policy](../canonical-bandit-model/policy.md) $\pi = (\pi_t)_{t \ge 1}$ for $K$ arms *follows Robust UCB* with
parameters $\varepsilon$, $c$, $v$ and $\hat\mu$ if, for every round $t \ge 1$ and every history $h$ of
$t - 1$ rounds, the probability measure $\pi_t(\cdot \mid h)$ on the arms puts mass $1$ on the set of arms $i$ at
which $B_{i,T_i(t-1),t}$ is largest. The source does not say how ties are broken, so every rule for breaking them,
random or not, that is measurable in the history gives such a policy.

## Depends on

- [Robust confidence bound for a mean estimator](robust-confidence-bound-for-a-mean-estimator.md)
- [History of a bandit interaction](../canonical-bandit-model/history.md)
- [Pull count of an arm](../canonical-bandit-model/pull-count.md)
- [Policy for a stochastic bandit](../canonical-bandit-model/policy.md)
- [Real logarithm](../../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md)
- [Real power of a real number](../../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow.md)

## Proof depends on

None.

## Sources

- S. Bubeck, N. Cesa-Bianchi and G. Lugosi, "Bandits With Heavy Tail", IEEE Transactions on Information Theory 59(11) (2013), 7711–7717, Section II, Fig. 1 (the Robust UCB policy, with the constants $c$ and $v$ of Assumption 1), p. 7712. The version read is the published text. <https://doi.org/10.1109/TIT.2013.2277869>
