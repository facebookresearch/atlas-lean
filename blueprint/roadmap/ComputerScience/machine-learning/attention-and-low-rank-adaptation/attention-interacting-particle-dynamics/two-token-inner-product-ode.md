# Exact inner-product ODE for two-token spherical self-attention

For two unit tokens under identity-value continuous-time self-attention at inverse temperature $\beta \ge 0$, their inner product $u(t) = \langle x_1(t), x_2(t) \rangle$ obeys the exact scalar ODE $\dot{u} = \frac{2}{1 + e^{\beta(1 - u)}}(1 - u^2)$.

Let $d \ge 2$ and $\beta \ge 0$, and let $(x_1(t), x_2(t)) \in (\mathbb{S}^{d-1})^2$ solve the identity-value ($Q = K = V = I_d$) continuous-time self-attention ODE

$$
\dot{x}_i(t) = \mathbf{P}_{x_i(t)^\perp}\!\left(\sum_{j=1}^{2} A_{ij}(t)\, x_j(t)\right), \qquad A_{ij}(t) = \frac{e^{\beta \langle x_i(t), x_j(t) \rangle}}{\sum_{k=1}^{2} e^{\beta \langle x_i(t), x_k(t) \rangle}}, \qquad i \in \{1, 2\}.
$$

Set $u(t) = \langle x_1(t), x_2(t) \rangle \in [-1, 1]$. Then:

1. **Exact scalar ODE.** For all $t \in \mathbb{R}$, $u(t)$ satisfies the autonomous ordinary differential equation

$$
\frac{d}{dt} \langle x_1(t), x_2(t) \rangle = \frac{2}{1 + e^{\beta(1 - \langle x_1(t), x_2(t) \rangle)}}\bigl(1 - \langle x_1(t), x_2(t) \rangle^2\bigr).
$$

In particular, $\dot{u}(t) > 0$ strictly whenever $-1 < u(t) < 1$, and $\dot{u}(t) = 0$ if and only if $u(t) \in \{-1, 1\}$.

2. **Midpoint direction conservation.** Whenever $u(0) > -1$, the vector sum $x_1(t) + x_2(t)$ remains nonzero and parallel to $x_1(0) + x_2(0)$ for all $t \ge 0$, so the unit midpoint $m(t) = (x_1(t) + x_2(t)) / \|x_1(t) + x_2(t)\|_2$ is constant along the flow.

**Proof.** Because $\|x_1\|_2 = \|x_2\|_2 = 1$, we have $\langle x_1, x_1 \rangle = \langle x_2, x_2 \rangle = 1$ and $\langle x_1, x_2 \rangle = \langle x_2, x_1 \rangle = u$. The off-diagonal attention weights agree and equal $a(u) = A_{12} = A_{21} = e^{\beta u} / (e^\beta + e^{\beta u}) = (1 + e^{\beta(1 - u)})^{-1} > 0$. Since $\mathbf{P}_{x_1^\perp}(x_1) = 0$ and $\mathbf{P}_{x_2^\perp}(x_2) = 0$, the particle equations simplify to

$$
\dot{x}_1 = a(u)\,(x_2 - u x_1), \qquad \dot{x}_2 = a(u)\,(x_1 - u x_2).
$$

Differentiating $u = \langle x_1, x_2 \rangle$ gives $\dot{u} = \langle \dot{x}_1, x_2 \rangle + \langle x_1, \dot{x}_2 \rangle = a(u)(1 - u^2) + a(u)(1 - u^2) = 2 a(u)(1 - u^2)$, which is the stated ODE. Adding the two vector equations gives $\frac{d}{dt}(x_1 + x_2) = a(u)(1 - u)(x_1 + x_2)$, so $x_1(t) + x_2(t) = \exp\bigl(\int_0^t a(u(s))(1 - u(s))\,ds\bigr)(x_1(0) + x_2(0))$. Since $\|x_1(0) + x_2(0)\|_2 = \sqrt{2(1 + u(0))} > 0$ when $u(0) > -1$, normalizing yields $m(t) = m(0)$ for all $t \ge 0$.

## Depends on

- [Continuous-time spherical self-attention ODE](continuous-time-self-attention-ode.md)
- [Global well-posedness and spherical invariance of self-attention ODEs](spherical-self-attention-well-posedness.md)

## Proof depends on

- [Continuous-time spherical self-attention ODE](continuous-time-self-attention-ode.md)
- [Global well-posedness and spherical invariance of self-attention ODEs](spherical-self-attention-well-posedness.md)

## Sources

- B. Geshkovski, C. Letrouit, Y. Polyanskiy, and P. Rigollet, *A mathematical perspective on transformers*, Bulletin of the American Mathematical Society 62(3) (2025), 427–479, Section 2.1 and Section 4 (two-token inner-product reduction). <https://doi.org/10.1090/bull/1863>
