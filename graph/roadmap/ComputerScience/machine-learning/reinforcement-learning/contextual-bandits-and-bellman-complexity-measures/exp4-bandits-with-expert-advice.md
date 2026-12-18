# EXP4: bandits with expert advice

Auer, Cesa-Bianchi, Freund and Schapire's EXP4 algorithm for adversarial bandits with expert advice has regret of order the square root of K T log N against the best of N experts, logarithmic in the number of experts.

**Theorem (Auer–Cesa-Bianchi–Freund–Schapire, 2002).** Consider $K \ge 2$ arms and $N \ge 1$ experts over $T \ge 1$ rounds. In round $t$ each expert $j$ gives a probability vector $\xi_t^j \in \Delta_K$ over arms, an oblivious adversary has chosen rewards $x_t(i) \in [0, 1]$, the learner pulls an arm $I_t$ and observes only $x_t(I_t)$. EXP4 maintains weights $w_t(j)$ over experts, pulls $I_t$ from $p_t = (1 - \gamma)\sum_j\frac{w_t(j)}{\sum_{j'}w_t(j')}\xi_t^j + \frac{\gamma}{K}\mathbf{1}$, forms importance-weighted reward estimates $\hat x_t(i) = x_t(i)\mathbf{1}[I_t = i]/p_t(i)$ and updates $w_{t+1}(j) = w_t(j)\exp\bigl(\frac{\gamma}{K}\langle \xi_t^j, \hat x_t \rangle\bigr)$. For $N = 1$, the learner simply draws $I_t$ from $\xi_t^1$ (no estimates are formed), and its expected reward equals that of the sole expert. For $N \ge 2$, with $\gamma = \min\bigl\{1, \sqrt{\frac{K\ln N}{(e - 1)T}}\bigr\} > 0$, so that $p_t(i) \ge \gamma/K > 0$ and every estimate is well defined, for every expert $j$,

$$
\sum_{t=1}^T\langle \xi_t^j, x_t \rangle - \mathbb{E}\sum_{t=1}^T x_t(I_t) \le 2\sqrt{e - 1}\,\sqrt{TK\ln N} .
$$

In particular, for a finite class $\Pi$ of policies mapping contexts to arms, contextual bandits have regret $O(\sqrt{TK\ln|\Pi|})$.

## Expansion

The analysis follows Exp3: the potential $W_t = \sum_jw_t(j)$ satisfies $\ln\frac{W_{T+1}}{W_1} \ge \frac{\gamma}{K}\sum_t\langle \xi_t^j, \hat x_t \rangle - \ln N$ for every $j$, and, using $e^z \le 1 + z + (e - 2)z^2$ for $z \le 1$ (valid because uniform mixing makes $\frac{\gamma}{K}\hat x_t(i) \le 1$), $\ln\frac{W_{t+1}}{W_t} \le \frac{\gamma/K}{1 - \gamma}\langle p_t, \hat x_t \rangle + \frac{(e-2)(\gamma/K)^2}{1 - \gamma}\sum_ip_t(i)\hat x_t(i)^2$-type bounds. Taking expectations of the unbiased estimates gives the source's bound $(e - 1)\gamma G + \frac{K\ln N}{\gamma}$ for $\gamma \in (0, 1)$, with $G \le T$ the best expert's expected reward, and choosing $\gamma$ gives the displayed bound. When the tuning gives $\gamma = 1$, that is $T \le K\ln N/(e - 1)$, the displayed right-hand side is at least $2(e - 1)T \ge T$, and the bound holds trivially because rewards lie in $[0, 1]$; no division by $1 - \gamma$ is needed. For $N = 1$ the regret is $0$.

Key unstated prerequisites needed before this node is ready for formalization:

- Importance-weighted reward estimates and their unbiasedness under uniform mixing.
- The exponential-weights potential argument of Exp3 lifted to experts' distributions.

## Depends on

- [Exp3 with uniform mixing: weak regret $(e-1)\gamma G_{\max} + K \ln K/\gamma$](../../online-learning-and-boosting/regret-in-the-experts-setting/exp3-gamma-weak-regret.md)

## Proof depends on

- [Exp3 with uniform mixing: weak regret $(e-1)\gamma G_{\max} + K \ln K/\gamma$](../../online-learning-and-boosting/regret-in-the-experts-setting/exp3-gamma-weak-regret.md)
- [Regret of multiplicative weights: $\eta \sum |\ell| + \ln n/\eta$ and $2\sqrt{T \ln n}$ at every horizon](../../online-learning-and-boosting/regret-in-the-experts-setting/multiplicative-weights-regret-bound.md)

## Sources

- P. Auer, N. Cesa-Bianchi, Y. Freund and R. E. Schapire, "The nonstochastic multiarmed bandit problem", SIAM Journal on Computing 32(1) (2002), 48–77, [doi:10.1137/S0097539701398375](https://doi.org/10.1137/S0097539701398375) (regret theorem for Exp4).
