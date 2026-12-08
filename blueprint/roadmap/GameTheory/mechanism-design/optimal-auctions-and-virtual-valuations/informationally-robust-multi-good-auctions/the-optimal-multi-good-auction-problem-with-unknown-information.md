# The optimal multi-good auction problem with unknown information

The *optimal auction problem* is the following instance of [maximum guarantee and minimum potential](maximum-guarantee-and-minimum-potential.md), in its limit form with unrestricted transfers. There are $L$ goods, values $\theta = (\theta_{il})$ lie in a finite set $\Theta \subset \mathbb R_+^{NL}$ with $\mu(\theta) > 0$ for every $\theta \in \Theta$, and for every $i$ some $\theta \in \Theta$ has $\theta_{il} = 0$ for all $l$. An outcome is an allocation $q_{il} \ge 0$ with $\sum_i q_{il} \le 1$ for each good and transfers $t_i \in \mathbb R$; agent $i$'s utility is $\sum_l \theta_{il} q_{il} - t_i$ and the designer's payoff is revenue $\sum_i t_i$.

Let $\mathcal M_k^0$ be the rules $(q, t)$ on $X(k)$ with $t_i(0, x_{-i}) = 0$ for all $i$ and $x_{-i}$. The bounding programs (18) and (19) are

$$
\max_{(q, t) \in \mathcal M_k^0} \sum_\theta \mu(\theta) \min_x \Big( \sum_i t_i(x) + \sum_i \Big( \sum_l \theta_{il} \nabla_i^+ q_{il}(x) - \nabla_i^+ t_i(x) \Big) \Big),
$$

$$
\min_{\sigma \in \mathcal I_k} \sum_x \max_{\tilde q, \tilde t} \sum_\theta \Big( \sum_i \tilde t_i\, \sigma(x, \theta) - \sum_i \Big( \sum_l \theta_{il} \tilde q_{il} - \tilde t_i \Big) \tilde\nabla_i^+ \sigma(x, \theta) \Big),
$$

where $\tilde q$ ranges over allocations of the $L$ goods and $\tilde t \in \mathbb R^N$, with the discrete derivatives of the [local bounding programs](local-bounding-programs-for-guarantees-and-potentials.md). Let

$$
\rho_i(x_i) = \Big(1 - \frac1k\Big)^{k x_i} \cdot \begin{cases} 1/k & \text{if } x_i < k, \\ 1 & \text{if } x_i = k, \end{cases} \qquad \rho(x) = \prod_i \rho_i(x_i).
$$

## Depends on

- [Maximum guarantee and minimum potential](maximum-guarantee-and-minimum-potential.md)
- [Local bounding programs for guarantees and potentials](local-bounding-programs-for-guarantees-and-potentials.md)

## Proof depends on

None.

## Sources

- Benjamin Brooks and Songzi Du, "On the Structure of Informationally Robust Optimal Mechanisms", Econometrica 92(5) (2024), 1391–1438, doi:10.3982/ECTA20240, Section 2 (p. 1397) and Section 5.1, programs (18)–(19) and Proposition 1 (pp. 1417–1418).
