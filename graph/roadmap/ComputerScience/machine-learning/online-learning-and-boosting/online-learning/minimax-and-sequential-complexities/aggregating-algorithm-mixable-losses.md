# Vovk aggregating algorithm for mixable losses

Vovk's aggregating algorithm competes with any finite set of experts for mixable losses, incurring an additive regret of only log N divided by the mixability constant, independently of the horizon.

**Theorem (Vovk, 1998).** Let a prediction game have outcome space $\Omega$, prediction space $\Gamma$ and loss $\lambda : \Omega \times \Gamma \to [0, \infty)$, and let $\eta > 0$. The game is $\eta$-mixable if for every $N \ge 1$, every probability vector $\pi \in \Delta_N$ and all $\gamma_1, \ldots, \gamma_N \in \Gamma$ there is $\gamma \in \Gamma$ with

$$
\lambda(\omega, \gamma) \le -\frac{1}{\eta}\ln\sum_{i=1}^N \pi_i e^{-\eta\lambda(\omega, \gamma_i)} \quad \text{for all } \omega \in \Omega .
$$

If the game is $\eta$-mixable, then for every $N \ge 1$, every $T \ge 1$ and every sequence of outcomes $\omega_1, \ldots, \omega_T$ and expert predictions $\gamma_{t,i}$, the aggregating algorithm with uniform prior (which at round $t$ predicts a $\gamma$ given by mixability for the weights $\pi_{t,i} \propto e^{-\eta\sum_{s<t}\lambda(\omega_s, \gamma_{s,i})}$) satisfies $\sum_{t=1}^T \lambda(\omega_t, \gamma_t) \le \min_{1 \le i \le N}\sum_{t=1}^T \lambda(\omega_t, \gamma_{t,i}) + \frac{\ln N}{\eta}$. For example, the square loss $\lambda(\omega, \gamma) = (\omega - \gamma)^2$ with binary outcomes $\Omega = \{a, b\}$ and predictions $\Gamma = [a, b]$, $a < b$, is $\eta$-mixable exactly for $\eta \le 2/(b - a)^2$, and the logarithmic loss is $1$-mixable.

## Expansion

Define the potential $\Phi_t = -\frac1\eta\ln\sum_i \frac1N e^{-\eta L_{t,i}}$ with $L_{t,i}$ the cumulative loss of expert $i$ after $t$ rounds (finite because losses are finite). Mixability at round $t$, applied with the normalized weights $\pi_t$, gives $\lambda(\omega_t, \gamma_t) \le \Phi_t - \Phi_{t-1}$. Telescoping, the learner's cumulative loss is at most $\Phi_T \le \min_i L_{T,i} + \frac{\ln N}{\eta}$. The square-loss constant is proved through the superprediction curve, not through concavity of $\gamma \mapsto e^{-\eta(\omega - \gamma)^2}$ in the raw prediction (which fails near $\eta = 2/(b-a)^2$). After rescaling to $a = 0$, $b = 1$, consider the curve $\gamma \mapsto (u(\gamma), v(\gamma)) = (e^{-\eta\gamma^2}, e^{-\eta(1-\gamma)^2})$, $\gamma \in [0, 1]$. Mixability for the two outcomes asks that every convex combination of points of this curve be dominated coordinatewise by some point of the curve, which holds exactly when $v$, as a function of $u$ along the curve, is concave; a direct computation of the second derivative shows that this is the case if and only if $\eta \le 2$. The prediction is then given by a substitution function: for the mixture values $g_\omega = -\frac1\eta\ln\sum_i\pi_ie^{-\eta(\omega - \gamma_i)^2}$, any $\gamma$ with $1 - \sqrt{g_1} \le \gamma \le \sqrt{g_0}$ works, and such $\gamma$ exists by the concavity.

Key unstated prerequisites needed before this node is ready for formalization:

- Mixability of a loss, the exponential-weights potential, and its telescoping bound.
- The superprediction-curve criterion for mixability with binary outcomes, the substitution function, and the computation of the square-loss constant $2/(b-a)^2$ and the log-loss constant $1$.

## Depends on

- [Regret of multiplicative weights: $\eta \sum |\ell| + \ln n/\eta$ and $2\sqrt{T \ln n}$ at every horizon](../../regret-in-the-experts-setting/multiplicative-weights-regret-bound.md)

## Proof depends on

- [Regret of multiplicative weights: $\eta \sum |\ell| + \ln n/\eta$ and $2\sqrt{T \ln n}$ at every horizon](../../regret-in-the-experts-setting/multiplicative-weights-regret-bound.md)

## Sources

- V. Vovk, "A game of prediction with expert advice", Journal of Computer and System Sciences 56(2) (1998), 153–173, [doi:10.1006/jcss.1997.1556](https://doi.org/10.1006/jcss.1997.1556) (main theorem for mixable games and the square-loss example).
