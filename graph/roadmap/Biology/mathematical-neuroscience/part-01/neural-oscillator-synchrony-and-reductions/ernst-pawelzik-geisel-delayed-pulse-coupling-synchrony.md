# Ernst-Pawelzik-Geisel delay-induced synchronization of pulse-coupled oscillators

For pulse-coupled oscillators with a transmission delay, the in-phase state is unstable for excitatory coupling and stable for inhibitory coupling, reversing the delay-free picture in which excitation synchronizes.

Let $N \ge 2$ identical oscillators have phases $\phi_i \in [0,1)$ advancing at unit speed with a concave increasing state function $U(\phi)$, firing at $\phi = 1$ and resetting to $0$, and let each firing produce, after a delay $\tau \in (0, 1)$, a pulse of strength $\varepsilon$ to all other oscillators that shifts their state $U \mapsto U + \varepsilon$ (excitation, $\varepsilon > 0$) or $U \mapsto U - |\varepsilon|$ (inhibition, $\varepsilon < 0$), with $|\varepsilon|$ small.

**Theorem (Ernst, Pawelzik and Geisel, 1995).** Under the hypotheses above, the in-phase synchronous solution exists, and for two oscillators the return map of a small phase difference $\delta_n$ after the $n$-th firing satisfies, to first order in $\varepsilon$,

$$
|\delta_{n+1}| > |\delta_n| \ \ (\varepsilon > 0), \qquad |\delta_{n+1}| < |\delta_n| \ \ (\varepsilon < 0) ,
$$

so synchrony is unstable for delayed excitation and stable for delayed inhibition; with excitation the network instead settles into out-of-phase or multi-cluster states.

## Depends on

None.

## Proof depends on

- [Mirollo–Strogatz synchronization of pulse-coupled oscillators](../../coupled-oscillators/ae-eventually-synchronized.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Pulse-coupled oscillators with delayed interactions and their firing return map.
2. Linearization of the return map at synchrony with delay and concavity of U.
3. Stability for inhibition, instability for excitation, and the resulting clustered states.

## Sources

- [U. Ernst, K. Pawelzik and T. Geisel, *Synchronization induced by temporal delays in pulse-coupled oscillators*, Phys. Rev. Lett. 74 (1995), 1570-1573](https://doi.org/10.1103/PhysRevLett.74.1570)
