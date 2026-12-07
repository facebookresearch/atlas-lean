# Mean-square prevalence under pure replacement

This page concerns a network of $n_0$ nodes whose infection probabilities do not evolve between events and change only through random Poisson replacements of nodes. It answers how the expected aggregate function $V$ evolves in time under these replacements alone.

**Setting.** Let $x(t) \in [0,1]^{n_0}$ be the vector of infection probabilities of the $n_0$ nodes, and let the aggregate (Lyapunov) function be

$$
V(x) = \frac{1}{n_0}\|x\|^2 \in [0,1],
$$

where $\|\cdot\|$ is the Euclidean norm. Let $V_0 = V(x(0))$ be its value at time $t = 0$. At the jump times of a homogeneous Poisson process of rate $\mu > 0$, a uniformly chosen node is assigned a fresh infection probability drawn from a continuous law $\Theta$ on $[0,1]$ with mean $m$ and variance $\sigma^2$. So $\mathbb{E}[\Theta^2] = \sigma^2 + m^2$ is the second moment of $\Theta$.

**Proposition.** If $\dot x = 0$ between jumps, $\mathbb{E}[V(x(t))] = (V_0 - \sigma^2 - m^2)e^{-\mu t/n_0} + \sigma^2 + m^2$, so $\mathbb{E}[V] \to \mathbb{E}[\Theta^2]$ independently of $\mu$.

## Depends on

None.

## Proof depends on

- [Expected jump of V under uniform replacement](expected-jump-of-v-under-uniform-replacement.md)

## Proof sketch

With $\dot x = 0$, $V$ moves only by its jump $\Delta V$ at the replacement times, so $dV = \Delta V\,dN_t$, where $N_t$ is the Poisson process and $\mathbb{E}[dN_t] = \mu\,dt$. Taking expectations and using the expected jump of $V$ at a replacement gives a linear ODE for $\mathbb{E}[V]$, whose solution is the formula.

## Sources

- Renato Vizuete, Paolo Frasca and Elena Panteley, "SIS Epidemics on Open Networks: A Replacement-Based Approximation", in *2024 European Control Conference (ECC)*, IEEE, 2024, 1602–1608, <https://doi.org/10.23919/ecc64448.2024.10591224>. Preprint version: arXiv:2403.16727 (2024), Proposition 3, <https://doi.org/10.48550/arXiv.2403.16727>.
