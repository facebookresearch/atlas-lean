# Dynamic matching with waiting costs and average welfare

Two kinds of agents, squares and rounds, arrive over periods $t = 1, 2, \dots$: in each period one square and one round arrive, the square of type $H$ with probability $p$ and $L$ otherwise, the round of type $h$ with probability $p$ and $l$ otherwise, with $0 \le p \le 1$, independently across sides and periods. $U_x(y)$ is the surplus of a type-$x$ agent from matching a type-$y$ agent, with $U_H(h) > U_H(l)$, $U_L(h) > U_L(l)$, $U_h(H) > U_h(L)$ and $U_l(H) > U_l(L)$. Write $U_{xy} = U_x(y) + U_y(x)$ for a square type $x$ and round type $y$, and assume $U = U_{Hh} + U_{Ll} - U_{Hl} - U_{Lh} > 0$. Each agent pays a cost $c > 0$ for every period spent waiting, and agents leave only by matching.

After the arrivals of period $t$, the queue is $s^t = (s_H, s_L, s_h, s_l) \in \mathbb Z^4_+$. A match profile $m^t = (m_{Hh}, m_{Hl}, m_{Lh}, m_{Ll}) \in \mathbb Z^4_+$ is _feasible_ if $m_{xh} + m_{xl} \le s_x$ for $x \in \{H, L\}$ and $m_{Hy} + m_{Ly} \le s_y$ for $y \in \{h, l\}$. The agents left after matching are $k_x = s_x - m_{xh} - m_{xl}$ and $k_y = s_y - m_{Hy} - m_{Ly}$, and the next queue adds the next period's arrivals to them, starting from $k^0 = 0$. The period's welfare is

$$w(s, m) = \sum_{x, y} m_{xy} U_{xy} - c \sum_{z \in \{H, L, h, l\}} k_z$$

for feasible $m$ and $-\infty$ otherwise. A _mechanism_ is a rule choosing the match profiles, seeing the current period's arrivals before choosing $m^t$. Its _average welfare_ is

$$v(\mu) = \liminf_{T \to \infty} \frac{1}{T} \mathbb E_\mu\big[\sum_{t=1}^T w(s^t, m^t)\big],$$

and $\mu^*$ is _optimal_ if $v(\mu^*) = \sup_\mu v(\mu)$.

## Expansion

Statement prerequisites:

None: the model uses only integer vectors, real numbers and expectations over the i.i.d. arrival types.

Proof prerequisites:

None: a definition has no proof.

## Sources

- Mariagiovanna Baccara, SangMok Lee and Leeat Yariv, "Optimal dynamic matching", Theoretical Economics 15 (2020), 1221–1278, Section 2 and Section 3.1. <https://doi.org/10.3982/TE3740>
