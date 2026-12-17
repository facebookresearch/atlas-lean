# Regret of multiplicative weights: $\eta \sum |\ell| + \ln n/\eta$ and $2\sqrt{T \ln n}$ at every horizon

Let $X$ be a finite set of $n$ experts and let $p_t$ be the play of the [multiplicative weights (polynomial weights) algorithm](polynomial-weights-algorithm.md) with rate $\eta$ on the loss vectors $\ell_0, \ell_1, \dots$.

1. If $0 < \eta \le 1/2$ and every loss of the first $T$ rounds lies in $[-1,1]$, then for every expert $i$,
$\sum_{t<T} \langle p_t, \ell_t\rangle \le \sum_{t<T} \ell_t(i) + \eta \sum_{t<T} |\ell_t(i)| + \frac{\ln n}{\eta}$.
2. If $T \ge 1$ and every loss of the first $T$ rounds lies in $[0,1]$, then the capped rate $\eta = \min\{\sqrt{\ln n / T}, 1/2\}$ gives external regret $\sum_{t<T} \langle p_t, \ell_t\rangle - \sum_{t<T} \ell_t(i)$ at most $2\sqrt{T \ln n}$ against every expert $i$, with no lower restriction on $T$.

## Sources

- Sanjeev Arora, Elad Hazan and Satyen Kale, "The Multiplicative Weights Update Method: a Meta-Algorithm and Applications", Theory of Computing 8, 2012, Theorem 2.1 (item 1).
- Avrim Blum and Yishay Mansour, "Learning, Regret Minimization, and Equilibria", in N. Nisan, T. Roughgarden, É. Tardos and V. V. Vazirani (eds.), Algorithmic Game Theory, Cambridge University Press, 2007, Chapter 4, Section 4.3, Theorem 4.6 and its capped-rate consequence on p. 13 (item 2).
