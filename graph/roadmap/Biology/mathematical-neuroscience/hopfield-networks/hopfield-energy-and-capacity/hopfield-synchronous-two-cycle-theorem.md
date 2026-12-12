# Period-two dichotomy for synchronous updates in symmetric Hopfield networks

Under parallel synchronous updates of a binary Hopfield network with symmetric weights, a bilinear two-step Lyapunov functional decreases strictly until the trajectory enters either a fixed point or a limit cycle of period two.

**Theorem.** Let $(W, \theta)$ be an $N$-neuron binary Hopfield network with symmetric weights $W = W^\top$ (no diagonal sign restriction required). Under parallel *synchronous* updates $s_i(t + 1) = \operatorname{sgn}(h_i(s(t)))$ (keeping $s_i(t + 1) = s_i(t)$ when $h_i(s(t)) = 0$), define the two-step bilinear functional

$$
L\bigl(s(t), s(t - 1)\bigr) = -\sum_{i=1}^N \sum_{j=1}^N W_{ij} s_i(t) s_j(t - 1) + \sum_{i=1}^N \theta_i\bigl(s_i(t) + s_i(t - 1)\bigr).
$$

1. For every $t \ge 1$, the one-step change satisfies

    $$
    L\bigl(s(t + 1), s(t)\bigr) - L\bigl(s(t), s(t - 1)\bigr) = -\sum_{i=1}^N \bigl(s_i(t + 1) - s_i(t - 1)\bigr)\, h_i(s(t)) \le 0,
    $$

    with strict inequality whenever $s(t + 1) \ne s(t - 1)$ and every changing site has $h_i(s(t)) \ne 0$.

2. Consequently, every synchronous trajectory on $\{-1, +1\}^N$ reaches either a fixed point ($s(t + 1) = s(t)$) or a limit cycle of exact period $2$ ($s(t + 2) = s(t) \ne s(t + 1)$); no cycle of period $\ge 3$ can occur.

**Derivation.** Using $W = W^\top$, subtracting the two expressions factors directly into $-\sum_i (s_i(t+1) - s_i(t-1)) h_i(s(t))$. To eliminate zero-field ties without altering any synchronous transition, replace $W$ by the symmetric perturbation $W_\varepsilon = W + \varepsilon I_N$ with $0 < \varepsilon < \min\{|h_i(s)| : h_i(s) \ne 0\}$: at every state $s$, non-zero fields keep their sign while any tie $h_i(s) = 0$ becomes $\varepsilon s_i \ne 0$ preserving the keep-on-tie rule $s_i(t+1) = s_i(t)$. The perturbed bilinear energy $L_\varepsilon$ therefore decreases strictly whenever $s(t + 1) \ne s(t - 1)$; finiteness of $\{-1, +1\}^N \times \{-1, +1\}^N$ forces $s(t + 1) = s(t - 1)$ on the periodic tail.

## Depends on

- [Binary Hopfield associative memory network and Lyapunov energy](binary-hopfield-network-and-energy.md)

## Proof depends on

- [Binary Hopfield associative memory network and Lyapunov energy](binary-hopfield-network-and-energy.md)

## Sources

- E. Goles-Chacc, F. Fogelman-Soulié, and D. Pellegrin, "Decreasing energy functions as a tool for studying threshold networks," *Discrete Applied Mathematics* 12(3) (1985), 261–277, Theorem 1. <https://doi.org/10.1016/0166-218X(85)90029-0>
- J. Bruck, "On the convergence properties of the Hopfield model," *Proceedings of the IEEE* 78(10) (1990), 1579–1585. <https://doi.org/10.1109/5.58341>
