# Traulsen-Claussen-Hauert adjusted replicator and Fokker-Planck limit of finite-population games

A Kramers–Moyal expansion of finite-population evolutionary game dynamics gives a Fokker–Planck approximation whose drift is the adjusted replicator dynamics and whose diffusion vanishes like one over population size.

Let a population of size $N$ play a $2 \times 2$ game, with $x = i/N$ the frequency of $A$, payoffs $\pi_A(x), \pi_B(x)$ and average payoff $\langle\pi\rangle(x) = x\pi_A + (1 - x)\pi_B$, all positive after adding background fitness. In the frequency-dependent Moran process let $T^\pm(x)$ be the probabilities that $i$ increases or decreases by one in one update, and embed the chain in continuous time with $N$ updates per unit time (transition rates $NT^\pm$). The states $x = 0$ and $x = 1$ are absorbing.

**Theorem (Traulsen, Claussen and Hauert, 2005).** Truncating the Kramers–Moyal expansion of the master equation of this continuous-time embedding at second order gives the Fokker–Planck approximation

$$
\partial_t\rho = -\partial_x\bigl[a(x)\rho\bigr] + \tfrac12\partial_x^2\bigl[b(x)\rho\bigr], \qquad a(x) = x(1 - x)\frac{\pi_A(x) - \pi_B(x)}{\langle\pi\rangle(x)}, \qquad b(x) = \frac{x(1 - x)}{N}\,\frac{\pi_A(x) + \pi_B(x)}{\langle\pi\rangle(x)},
$$

where $a = T^+ - T^-$ and $b = (T^+ + T^-)/N$ are the first two jump moments; for an exactly timed discrete-step chain the conditional variance instead subtracts $(T^+ - T^-)^2/N$, a different term of the same order $N^{-1}$ at fixed selection, so the two clocks give different diffusion coefficients. As $N \to \infty$ the dynamics converges to the adjusted replicator equation $\dot x = a(x)$, while the pairwise-comparison (local update) process gives a drift proportional to $x(1 - x)(\pi_A - \pi_B)$. The approximation describes the interior dynamics; it does not capture the absorbing atoms at $x \in \{0, 1\}$ except through the boundary behaviour of $a$ and $b$.

## Depends on

None.

## Proof depends on

- [Kurtz's law of large numbers for density-dependent jump processes](../../../../../Chemistry/chemical-kinetics/kurtz-s-law-of-large-numbers-for-reaction-networ/tendsto-measure-deviation-of-eq.md)
- [Itô's formula](../../../../../Probability/stochastic-calculus/it-s-formula/ito-formula-for-ito-processes-with-bounded-coeff.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Birth–death processes for evolutionary games and their continuous-time embedding.
2. Kramers–Moyal expansion of the master equation, the first two jump moments and the Fokker–Planck and Langevin approximations.
3. Large-N limit to adjusted or standard replicator dynamics; role of the absorbing endpoints.

## Sources

- [A. Traulsen, J. C. Claussen and C. Hauert, *Coevolutionary dynamics: from finite to infinite populations*, Phys. Rev. Lett. 95 (2005), 238701](https://doi.org/10.1103/PhysRevLett.95.238701)
