# Open-hemisphere invariance and exponential clustering for spherical self-attention

Whenever all $n \ge 2$ initial unit tokens lie in a common open hemisphere of $\mathbb{S}^{d-1}$, that hemisphere is positively invariant and all tokens converge exponentially fast to a single limit point for every $\beta \ge 0$.

Let $d \ge 2$, $n \ge 2$, and $\beta \ge 0$, and let $x(t) = (x_1(t), \dots, x_n(t)) \in (\mathbb{S}^{d-1})^n$ solve either the identity-value SA ODE or the identity-value USA ODE. Suppose there exists a unit vector $w \in \mathbb{S}^{d-1}$ such that

$$
\delta_0 := \min_{1 \le i \le n} \langle x_i(0), w \rangle > 0.
$$

Then:

1. **Positive invariance of the spherical cap.** For every $t \ge 0$, $\min_{1 \le i \le n} \langle x_i(t), w \rangle$ is nondecreasing in $t$, so all tokens remain inside the closed spherical cap $\{z \in \mathbb{S}^{d-1} : \langle z, w \rangle \ge \delta_0\}$.
2. **Exponential consensus.** There exist a limit point $x^* \in \mathbb{S}^{d-1}$ (with $\langle x^*, w \rangle \ge \delta_0$) and constants $C, \lambda > 0$ depending on $n$, $\beta$, and $\delta_0$ such that

$$
\max_{1 \le i \le n} \|x_i(t) - x^*\|_2 \le C e^{-\lambda t}, \qquad t \ge 0.
$$

In particular, the minimum pairwise inner product $\min_{i, j} \langle x_i(t), x_j(t) \rangle$ converges exponentially to $1$.

## Depends on

- [Global well-posedness and spherical invariance of self-attention ODEs](spherical-self-attention-well-posedness.md)
- [Exponential collapse and antipodal instability for two-token self-attention](two-token-exponential-collapse-and-antipodal-instability.md)

## Proof depends on

- [Global well-posedness and spherical invariance of self-attention ODEs](spherical-self-attention-well-posedness.md)
- [One-sided decay estimate for a linear differential inequality](../../../../Analysis/ordinary-differential-equations/gronwall-inequality/differential-inequalities-and-comparison/le-of-decay.md)

## Background

- [Token clustering in continuous-time spherical self-attention](../attention-lipschitz-and-rank-collapse/attention-token-clustering-and-ergodicity.md): high-level summary of spherical self-attention clustering regimes

## Sources

- B. Geshkovski, C. Letrouit, Y. Polyanskiy, and P. Rigollet, *A mathematical perspective on transformers*, Bulletin of the American Mathematical Society 62(3) (2025), 427–479, Lemma 6.4 (open-hemisphere clustering). <https://doi.org/10.1090/bull/1863>
