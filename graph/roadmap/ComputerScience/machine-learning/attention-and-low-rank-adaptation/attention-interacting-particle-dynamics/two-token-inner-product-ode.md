# Exact inner-product ODE for two-token spherical self-attention

For two initially orthogonal unit tokens under identity-value continuous-time self-attention at inverse temperature $\beta \ge 0$, their inner product $u(t) = \langle x_1(t), x_2(t) \rangle$ obeys $\dot{u} = \frac{2}{1 + e^{\beta(1 - u)}}(1 - u^2)$ with $u(0) = 0$.

Let $d \ge 2$ and $\beta \ge 0$, and let $x_1(0), x_2(0) \in \mathbb{S}^{d-1}$ be orthogonal unit tokens ($\langle x_1(0), x_2(0) \rangle = 0$) evolving under the identity-value ($Q = K = V = I_d$) continuous-time self-attention ODE

$$
\dot{x}_i(t) = \mathbf{P}_{x_i(t)^\perp}\!\left(\sum_{j=1}^{2} A_{ij}(t)\, x_j(t)\right), \qquad A_{ij}(t) = \frac{e^{\beta \langle x_i(t), x_j(t) \rangle}}{\sum_{k=1}^{2} e^{\beta \langle x_i(t), x_k(t) \rangle}}, \qquad i \in \{1, 2\}.
$$

Then the pairwise inner product $u(t) = \langle x_1(t), x_2(t) \rangle$ solves the autonomous scalar ODE (the case $n = 2$ of Theorem 6.8 in Geshkovski et al., 2025):

$$
\dot{u}(t) = \frac{2}{1 + e^{\beta(1 - u(t))}}\bigl(1 - u(t)^2\bigr), \qquad u(0) = 0.
$$

## Depends on

- [Continuous-time spherical self-attention ODE](continuous-time-self-attention-ode.md)
- [Global well-posedness and spherical invariance of self-attention ODEs](spherical-self-attention-well-posedness.md)

## Proof depends on

- [Continuous-time spherical self-attention ODE](continuous-time-self-attention-ode.md)
- [Global well-posedness and spherical invariance of self-attention ODEs](spherical-self-attention-well-posedness.md)

## Sources

- B. Geshkovski, C. Letrouit, Y. Polyanskiy, and P. Rigollet, *A mathematical perspective on transformers*, Bulletin of the American Mathematical Society 62(3) (2025), 427–479, Section 6.2, Theorem 6.8 ($n = 2$). <https://doi.org/10.1090/bull/1863>
