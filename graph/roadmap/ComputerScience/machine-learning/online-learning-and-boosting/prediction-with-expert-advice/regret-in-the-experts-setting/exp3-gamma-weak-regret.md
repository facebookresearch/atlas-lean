# Exp3 with uniform mixing: weak regret $(e-1)\gamma G_{\max} + K \ln K/\gamma$

Consider a bandit with $K \ge 1$ arms $a \in \{1, \dots, K\}$, a horizon $T \ge 0$ with rounds $t \in \{0, \dots, T-1\}$,
and a reward table $x = (x_{t,a})$ with every reward $x_{t,a} \in [0,1]$, fixed in advance by an oblivious adversary. Let
$G_{\max} = \max_a \sum_{t<T} x_{t,a}$. Exp3 with mixing parameter $\gamma \in (0,1]$ keeps weights $w_t(a)$, starting from
$w_0(a) = 1$ for every arm $a$. In round $t$ it plays the arm $I_t$ drawn from
$p_t(a) = (1-\gamma)\, w_t(a)/\sum_b w_t(b) + \gamma/K$, observes the reward $x_{t,I_t}$ of that arm only, forms the
importance-weighted estimate $\hat g_t(a) = x_{t,I_t}\mathbf{1}[a = I_t]/p_t(I_t)$, and updates
$w_{t+1}(a) = w_t(a) \exp(\gamma \hat g_t(a)/K)$. Then, for every $\gamma \in (0,1]$ and every such table, the weak regret
satisfies

$$
G_{\max} - \mathbb{E}\Big[\sum_{t<T} x_{t,I_t}\Big] \le (e-1)\gamma G_{\max} + \frac{K \ln K}{\gamma},
$$

where the expectation is under the [action law](../../../reinforcement-learning/bandits-and-exploration/multi-armed-bandits/oblivious-adversarial-bandit-model/action-law.md)
of Exp3 on the table, so that the left side is the [regret](../../../reinforcement-learning/bandits-and-exploration/multi-armed-bandits/oblivious-adversarial-bandits.md)
of Exp3 on the table. Moreover, there is a $\gamma \in (0,1]$, depending only on $K$ and $T$ and not on the table, such
that on every such table the weak regret is at most $2\sqrt{(e-1) T K \ln K}$. The setting of the source, with $T \ge 1$
rounds, is a special case of the first bound, and the second is the source's tuned bound for the upper bound $T$ on
$G_{\max}$, whose choice of $\gamma$ applies when $K \ge 2$ and $T \ge 1$; with one arm or no rounds the weak regret
is $0$.

## Proof sketch

Write $W_t = \sum_a w_t(a)$ and let $a^*$ be an arm with $\sum_{t<T} x_{t,a^*} = G_{\max}$. Since $p_t(a) \ge \gamma/K$,
every exponent $\gamma \hat g_t(a)/K$ lies in $[0, 1]$. The inequalities $e^y \le 1 + y + (e-2)y^2$ for $0 \le y \le 1$
and $\ln y \le y - 1$, with $(1-\gamma)\, w_t(a)/W_t \le p_t(a)$, give along every sequence of draws

$$
(1-\gamma) \ln \frac{W_T}{W_0} \le \frac{\gamma}{K} \sum_{t<T} x_{t,I_t} + (e-2)\frac{\gamma^2}{K^2} \sum_{t<T} \sum_a \hat g_t(a).
$$

Because the initial weights are $1$, $W_0 = K$ and $\ln (W_T/W_0) \ge \frac{\gamma}{K} \sum_{t<T} \hat g_t(a^*) - \ln K$.
The estimates are unbiased: given the earlier rounds, $\mathbb{E}[\hat g_t(a)] = x_{t,a}$. Taking expectations, and
using $\sum_{t<T} \sum_a x_{t,a} \le K G_{\max}$, gives the first bound. For the second, with $K \ge 2$ and $T \ge 1$, take
$\gamma = \min\{1, \sqrt{K \ln K/((e-1)T)}\}$ and use $G_{\max} \le T$; when $\gamma = 1$, the weak regret is at most
$T \le 2\sqrt{(e-1) T K \ln K}$.

## Sources

- Peter Auer, Nicolò Cesa-Bianchi, Yoav Freund and Robert E. Schapire, "The Nonstochastic Multiarmed Bandit Problem", SIAM Journal on Computing 32 (2002), Section 3: Figure 1 (algorithm Exp3, with initial weights $w_i(1) = 1$), Theorem 3.1 and Corollary 3.2 (with the bound $g = T$ on $G_{\max}$).
