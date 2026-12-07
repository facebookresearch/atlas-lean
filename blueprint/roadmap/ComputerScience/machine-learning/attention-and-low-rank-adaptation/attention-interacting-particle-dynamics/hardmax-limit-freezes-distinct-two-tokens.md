# Zero-temperature hardmax limit freezes distinct two-token configurations

Removing finite inverse temperature by taking $\beta \to +\infty$ sends the off-diagonal attention weight to zero whenever $\langle x_1, x_2 \rangle < 1$, freezing distinct unit tokens at their initial positions instead of collapsing them.

Let $d \ge 2$, let $x_1, x_2 \in \mathbb{S}^{d-1}$ be two distinct unit tokens (equivalently $u = \langle x_1, x_2 \rangle < 1$), and let $A_{ij}^{(\beta)}(x_1, x_2)$ be the identity-value softmax attention weights at inverse temperature $\beta \ge 0$.

Then:

1. **Vanishing off-diagonal weight.** Since $1 - u > 0$,

$$
\lim_{\beta \to +\infty} A_{12}^{(\beta)}(x_1, x_2) = \lim_{\beta \to +\infty} \frac{1}{1 + e^{\beta(1 - u)}} = 0, \qquad \lim_{\beta \to +\infty} A_{11}^{(\beta)}(x_1, x_2) = 1,
$$

and identically for $A_{21}^{(\beta)}$ and $A_{22}^{(\beta)}$.

2. **Freezing of distinct tokens.** Consequently, the limiting hardmax vector field vanishes identically at $(x_1, x_2)$:

$$
F_i^{\infty}(x_1, x_2) = \mathbf{P}_{x_i^\perp}(x_i) = 0, \qquad i \in \{1, 2\},
$$

and the limiting inner-product drift vanishes: $\lim_{\beta \to +\infty} \frac{2}{1 + e^{\beta(1 - u)}}(1 - u^2) = 0$. Therefore every pair of distinct unit tokens is a stationary equilibrium of the zero-temperature hardmax dynamics, demonstrating that finiteness of $\beta$ is essential for two-token collapse.

**Proof.** Because $\|x_1\|_2 = \|x_2\|_2 = 1$ and $x_1 \ne x_2$, we have $2(1 - u) = \|x_1 - x_2\|_2^2 > 0$, so $1 - u > 0$. Thus $\beta(1 - u) \to +\infty$ as $\beta \to +\infty$, giving $e^{\beta(1 - u)} \to +\infty$, $A_{12}^{(\beta)} \to 0$, and $A_{11}^{(\beta)} = 1 - A_{12}^{(\beta)} \to 1$. Hence $M_i(x_1, x_2) = \{i\}$ and $F_i^\infty(x_1, x_2) = \mathbf{P}_{x_i^\perp}(x_i) = x_i - \langle x_i, x_i \rangle x_i = 0$.

## Depends on

- [Exact inner-product ODE for two-token spherical self-attention](two-token-inner-product-ode.md)
- [Zero-temperature hardmax attention and spherical Voronoi cells](hardmax-attention-voronoi-operator.md)

## Proof depends on

- [Exact inner-product ODE for two-token spherical self-attention](two-token-inner-product-ode.md)
- [Zero-temperature hardmax attention and spherical Voronoi cells](hardmax-attention-voronoi-operator.md)

## Sources

- B. Geshkovski, C. Letrouit, Y. Polyanskiy, and P. Rigollet, *A mathematical perspective on transformers*, Bulletin of the American Mathematical Society 62(3) (2025), 427–479, Section 2.2 and Section 5 (zero-temperature freezing vs finite-temperature clustering). <https://doi.org/10.1090/bull/1863>
