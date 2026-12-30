# Regret of multiplicative weights: $\eta \sum |\ell| + \ln n/\eta$ and $2\sqrt{T \ln n}$ at every horizon

Fix a finite set $X$ of $n$ experts, a horizon $T$ and an expert $i \in X$. [Multiplicative weights](polynomial-weights-algorithm.md) with rate $\eta$ is run against loss vectors $\ell_0, \ell_1, \ldots \colon X \to \mathbb{R}$: every expert starts with weight $w_0(j) = 1$, the weights are updated by $w_{t+1}(j) = w_t(j)\,(1 - \eta\,\ell_t(j))$, and in round $t$ the algorithm plays $p_t(j) = w_t(j) / \sum_{k \in X} w_t(k)$, read as $0$ when the total weight is $0$. Write $\langle p_t, \ell_t\rangle = \sum_{j \in X} p_t(j)\,\ell_t(j)$; $\ln$ is the natural logarithm.

1. Suppose $0 < \eta \le 1/2$ and $-1 \le \ell_t(j) \le 1$ whenever $t < T$ and $j \in X$. Then the expected loss accumulated over the rounds $t < T$ obeys
$\sum_{t < T} \langle p_t, \ell_t\rangle \le \sum_{t < T} \ell_t(i) + \eta \sum_{t < T} |\ell_t(i)| + \frac{\ln n}{\eta}$.
2. Suppose $T \ge 1$, $0 \le \ell_t(j) \le 1$ whenever $t < T$ and $j \in X$, and $\eta = \min\{\sqrt{\ln n / T}, 1/2\}$. Then the external regret with respect to $i$ obeys
$\sum_{t < T} \langle p_t, \ell_t\rangle - \sum_{t < T} \ell_t(i) \le 2\sqrt{T \ln n}$.

## Proof sketch

For one expert, the play is concentrated on that expert, so item 2 has zero regret even though its prescribed rate is zero. The potential $W_t = \sum_i w_t(i)$ satisfies $W_{t+1} = W_t(1 - \eta\langle p_t, \ell_t\rangle)$, so $\ln W_T \le \ln n - \eta L^T$ by $\ln(1-x) \le -x$. Lower-bound $\ln W_T \ge \sum_t \ln(1 - \eta \ell_t(i)) \ge -\eta\sum_t \ell_t(i) - \eta^2 \sum_t \ell_t(i)^2$ for $\eta|\ell| \le 1/2$. For item 2, when $T < 4\ln n$ the cap $\eta = 1/2$ is used and the trivial bound $T \le 2\sqrt{T\ln n}$ applies.

## Remarks

The source's claims beyond the statement above. Blum and Mansour prove the bound of item 2 first for Randomized Weighted Majority on binary losses, of which the Polynomial Weights algorithm is the extension to losses in $[0,1]$ (Section 4.3, Theorems 4.5 and 4.6).

## Sources

- Sanjeev Arora, Elad Hazan and Satyen Kale, "The Multiplicative Weights Update Method: a Meta-Algorithm and Applications", Theory of Computing 8, 2012.
- Avrim Blum and Yishay Mansour, "Learning, Regret Minimization, and Equilibria", in N. Nisan, T. Roughgarden, É. Tardos and V. V. Vazirani (eds.), Algorithmic Game Theory, Cambridge University Press, 2007, Chapter 4.
