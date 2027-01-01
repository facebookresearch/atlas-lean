# Stochastic patent race

A stochastic patent race is a continuous-time contest in which each firm's R&D spending buys a constant Poisson hazard of discovery, discovery times are independent, and the first firm to discover wins a patent of fixed present value while all others get nothing.

**Setting.** There are $n\ge 1$ firms, time $t\ge 0$, and interest rate $r>0$. A hazard function $h:[0,\infty)\to[0,\infty)$ is continuous, strictly increasing, with $h(0)=0$. Firm $i$ chooses $x_i\ge 0$; its discovery time $\tau_i$ is exponential with rate $h(x_i)$, independently across firms, and $\tau_i=\infty$ if $h(x_i)=0$. The patent prize has present value $V>0$ at the discovery date. Write $H=\sum_{j=1}^n h(x_j)$ and $a_i=H-h(x_i)$.

**Definition (Stochastic patent race).** The race ends at $\tau=\min_j\tau_j$, and the firm attaining the minimum receives $V$. If $H=0$, no discovery is ever made, the race does not end and nobody receives the prize. Two cost conventions are standard.

- Lump-sum (Loury): $x_i$ is paid once at $t=0$, and

    $$
    \Pi_i^{L}(x)=\frac{V\,h(x_i)}{r+H}-x_i .
    $$

- Flow (Lee-Wilde): a fixed cost $F\ge 0$ is paid at $t=0$ and $x_i$ is paid per unit time until $\tau$, and

    $$
    \Pi_i^{LW}(x)=\frac{V\,h(x_i)-x_i}{r+H}-F .
    $$

**Conventions.** When $H>0$, firm $i$ wins with probability $h(x_i)/H$, and the expected discount factor at the end of the race is $H/(r+H)$. The denominator $r+H$ is strictly positive because $r>0$. A drastic-innovation variant adds an incumbent earning a flow profit until the race ends.

## Depends on

None.

## Proof depends on

None.

## Sources

- Glenn C. Loury, Market structure and innovation, Quarterly Journal of Economics 93(3) (1979), 395-410: [doi:10.2307/1883165](https://doi.org/10.2307/1883165)
- Tom Lee and Louis L. Wilde, Market structure and innovation: a reformulation, Quarterly Journal of Economics 94(2) (1980), 429-436: [doi:10.2307/1884551](https://doi.org/10.2307/1884551)
