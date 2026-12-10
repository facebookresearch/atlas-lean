# Small-beta synchronization and the spherical Kuramoto limit

At $\beta = 0$, identity-value spherical self-attention reduces to the spherical Kuramoto consensus flow, giving almost-everywhere clustering in every dimension $d \ge 2$, extending to small $\beta > 0$ via Theorem 4.3.

Let $d \ge 2$ and $n \ge 2$. At $\beta = 0$, the identity-value SA and USA ODEs coincide and take the **spherical Kuramoto consensus form**

$$
\dot{x}_i(t) = \mathbf{P}_{x_i(t)^\perp}\!\left(\frac{1}{n} \sum_{j=1}^{n} x_j(t)\right) = \bar{x}(t) - \langle x_i(t), \bar{x}(t) \rangle x_i(t), \qquad \bar{x}(t) = \frac{1}{n} \sum_{j=1}^{n} x_j(t).
$$

1. **Infinite-temperature synchronization ($\beta = 0$).** For every $d \ge 2$ and $n \ge 2$, the flow is the gradient ascent of $E_0(x) = \frac{1}{n}\sum_{i, j=1}^n \langle x_i, x_j \rangle$ on $(\mathbb{S}^{d-1})^n$ (Appendix A), every non-consensus equilibrium (either $\bar{x} = 0$, or some $x_i = -\bar{x} / \|\bar{x}\|_2$) is unstable, and Lebesgue-almost every initial configuration in $(\mathbb{S}^{d-1})^n$ converges to a single cluster (Theorem 4.1).

2. **Small-$\beta$ regime.** For $d \ge 2$ and $n \ge 2$, there is a numerical constant $C > 0$ such that whenever $\beta \le C n^{-1}$, Lebesgue-almost every initial configuration in $(\mathbb{S}^{d-1})^n$ converges under (SA) and under (USA) to a single cluster as $t \to +\infty$; when $d = 2$, $\beta \le 1$ suffices (Theorem 4.3).

## Depends on

- [Spherical self-attention interaction energy](spherical-attention-interaction-energy.md)
- [Unnormalized self-attention as a spherical Wasserstein-2 gradient flow](usa-wasserstein-gradient-flow.md)

## Proof depends on

- [Spherical self-attention interaction energy](spherical-attention-interaction-energy.md)
- [Unnormalized self-attention as a spherical Wasserstein-2 gradient flow](usa-wasserstein-gradient-flow.md)

## Sources

- B. Geshkovski, C. Letrouit, Y. Polyanskiy, and P. Rigollet, *A mathematical perspective on transformers*, Bulletin of the American Mathematical Society 62(3) (2025), 427–479, Section 4 (Theorems 4.1 and 4.3) and Appendix A. <https://doi.org/10.1090/bull/1863>
- J. Markdahl, J. Thunberg, and J. Gonçalves, *Global convergence properties of a consensus protocol on the $n$-sphere*, 2016 IEEE 55th Conference on Decision and Control (CDC), 3487–3492, Theorem 1. <https://doi.org/10.1109/CDC.2016.7798792>
