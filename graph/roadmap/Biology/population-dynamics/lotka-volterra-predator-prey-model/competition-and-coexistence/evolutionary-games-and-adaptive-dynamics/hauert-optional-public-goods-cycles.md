# Hauert-De Monte-Hofbauer-Sigmund optional public goods game cycles

In optional public goods games with cooperators, defectors and loners, the replicator dynamics has closed orbits around a neutrally stable interior equilibrium when the multiplication factor exceeds two.

Groups of $N \ge 3$ players are drawn from an infinite population of cooperators ($x$), defectors ($y$) and loners ($z$). Participants form a public good: each cooperator contributes $c > 0$, contributions are multiplied by $r$ with $1 < r < N$ and shared equally among participants; loners do not participate and receive $\sigma c$ with $0 < \sigma < r - 1$; a participant alone receives $\sigma c$. Payoffs drive the replicator dynamics on the simplex $\{x + y + z = 1\}$.

**Theorem (Hauert, De Monte, Hofbauer and Sigmund, 2002).** If $r > 2$, there is a unique interior equilibrium $Q$, and after a change of variables the dynamics admits a constant of motion, so every interior orbit other than $Q$ is a closed periodic orbit surrounding $Q$ (rock–paper–scissors cycles of cooperators, defectors and loners). If $r < 2$, there is no interior equilibrium and every interior orbit converges to the loner vertex $z = 1$ (along a homoclinic loop):

$$
r > 2 \implies \text{all interior orbits} \ne Q \ \text{are periodic}, \qquad r < 2 \implies \lim_{t \to \infty} z(t) = 1.
$$

Volunteering thus sustains cooperation through cyclic dominance, although time-averaged payoffs equal the loner payoff.

## Depends on

None.

## Proof depends on

- [Folk theorem of evolutionary game dynamics](../../../../../Biology/population-dynamics/replicator-dynamics/folk-theorem-of-evolutionary-game-dynamics.md)
- [First integral of the Lotka–Volterra system](../../../../../Biology/population-dynamics/lotka-volterra-predator-prey-model/first-integral.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. The optional public goods game and the expected payoffs of cooperators, defectors and loners.
2. Replicator dynamics, the change of variables and the conserved quantity.
3. Classification: closed orbits for r > 2 and convergence to loners for r < 2.

## Sources

- [C. Hauert, S. De Monte, J. Hofbauer and K. Sigmund, *Replicator dynamics for optional public good games*, J. Theor. Biol. 218 (2002), 187-194](https://doi.org/10.1006/jtbi.2002.3067)
- [C. Hauert, S. De Monte, J. Hofbauer and K. Sigmund, *Volunteering as Red Queen mechanism for cooperation in public goods games*, Science 296 (2002), 1129-1132](https://doi.org/10.1126/science.1070582)
