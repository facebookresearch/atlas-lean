# Leibler-Huse porters-versus-rowers duty-ratio theorem

Leibler and Huse classified motors by duty ratio $r$, the fraction of time attached: the probability that none of $N$ independent motors is attached is $(1-r)^N$, so low-duty rowers need about $\ln(1/\epsilon)/r$ motors to keep a filament attached except a fraction $\epsilon$ of the time.

Let $N\ge1$ identical motors alternate independently, at stationarity, between an attached phase of mean duration $\tau_{\mathrm{on}}>0$ and a detached phase of mean duration $\tau_{\mathrm{off}}\ge0$, and let $r=\tau_{\mathrm{on}}/(\tau_{\mathrm{on}}+\tau_{\mathrm{off}})$.

**Theorem (Leibler and Huse, 1993).** Under the hypotheses above each motor is attached with stationary probability $r$, the probability that no motor is attached is $(1-r)^N$, and for $0<r<1$ and $\epsilon\in(0,1)$

$$
(1-r)^N\le\epsilon\iff N\ge\frac{\ln(1/\epsilon)}{-\ln(1-r)},
$$

the right-hand side being asymptotic to $\ln(1/\epsilon)/r$ as $r\to0$. Thus motors with small $r$ (rowers) must act in large groups, while a motor with $r$ close to $1$ (porter) stays attached most of the time on its own.

## Depends on

None.

## Proof depends on

- [Overdamped Smoluchowski equation in a periodic potential](../../../biophysics/brownian-ratchets-and-molecular-motors/overdamped-smoluchowski-equation-in-periodic-potential.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Two-state stochastic motors with attached and detached phases and their duty ratio
2. Stationary occupancy of N independent motors and the probability that none is attached
3. Ensemble size needed for a prescribed detached fraction, contrasting low-duty rowers and high-duty porters

## Sources

- [S. Leibler and D. A. Huse, *Porters versus rowers: a unified stochastic model of motor proteins*, J. Cell Biol. 121 (1993), 1357-1368](https://doi.org/10.1083/jcb.121.6.1357)
