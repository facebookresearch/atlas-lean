# Small-beta synchronization and the spherical Kuramoto limit

At $\beta = 0$, identity-value spherical self-attention reduces to the spherical Kuramoto–Lohe consensus flow, giving almost-everywhere clustering in every dimension $d \ge 2$, with perturbation to small $\beta > 0$ on $\mathbb{S}^1$.

Let $d \ge 2$ and $n \ge 2$. At $\beta = 0$, the identity-value SA and USA ODEs coincide and take the **spherical Kuramoto–Lohe consensus form**

$$
\dot{x}_i(t) = \mathbf{P}_{x_i(t)^\perp}\!\left(\frac{1}{n} \sum_{j=1}^{n} x_j(t)\right) = \bar{x}(t) - \langle x_i(t), \bar{x}(t) \rangle x_i(t), \qquad \bar{x}(t) = \frac{1}{n} \sum_{j=1}^{n} x_j(t).
$$

1. **Infinite-temperature synchronization ($\beta = 0$).** For every $d \ge 2$ and $n \ge 2$, the alignment energy $E_0(x) = \frac{1}{2}\|\bar{x}\|_2^2$ satisfies $\dot{E}_0 = \frac{1}{n}\sum_{i=1}^n \|\dot{x}_i\|_2^2 \ge 0$, every non-consensus equilibrium (either $\bar{x} = 0$, or some $x_i = -\bar{x} / \|\bar{x}\|_2$) is unstable, and Lebesgue-almost every initial configuration in $(\mathbb{S}^{d-1})^n$ converges to a single cluster.

2. **Small-$\beta$ regime on the circle ($d = 2$).** For $d = 2$ and $n \ge 2$, there exists a small inverse-temperature regime ($\beta \ge 0$ sufficiently small as established in Geshkovski et al., 2025, Theorem 4.3) in which Lebesgue-almost every initial configuration in $(\mathbb{S}^1)^n$ converges to a single cluster as $t \to +\infty$.

## Depends on

- [Spherical self-attention interaction energy](spherical-attention-interaction-energy.md)
- [Unnormalized self-attention as a spherical Wasserstein-2 gradient flow](usa-wasserstein-gradient-flow.md)

## Proof depends on

- [Spherical self-attention interaction energy](spherical-attention-interaction-energy.md)
- [Unnormalized self-attention as a spherical Wasserstein-2 gradient flow](usa-wasserstein-gradient-flow.md)

## Sources

- B. Geshkovski, C. Letrouit, Y. Polyanskiy, and P. Rigollet, *A mathematical perspective on transformers*, Bulletin of the American Mathematical Society 62(3) (2025), 427–479, Section 4, Theorem 4.3. <https://doi.org/10.1090/bull/1863>
- J. Markdahl, J. Thunberg, and J. Gonçalves, *Global convergence properties of a consensus protocol on the $n$-sphere*, 2016 IEEE 55th Conference on Decision and Control (CDC), 3487–3492, Theorem 1. <https://doi.org/10.1109/CDC.2016.7798792>
