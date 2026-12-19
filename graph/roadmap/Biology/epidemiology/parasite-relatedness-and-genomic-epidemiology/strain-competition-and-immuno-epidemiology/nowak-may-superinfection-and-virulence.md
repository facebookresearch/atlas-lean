# Nowak–May superinfection and the evolution of parasite virulence

When more virulent strains can superinfect hosts already infected by less virulent ones, a strain can invade a resident even if its basic reproduction number is smaller, so superinfection selects for virulence above the level that maximizes $R_0$ and allows coexistence of several strains.

Let susceptibles $x$ be recruited at rate $k>0$ and die at rate $u>0$, and let strains $i=1,\dots,n$ have transmission $\beta_i>0$ and virulence $\alpha_i\ge 0$, ordered $\alpha_1<\dots<\alpha_n$, with $R_i=\beta_i k/(u(u+\alpha_i))$. Hosts infected by strain $i$ ($y_i$) are superinfected by strain $j>i$ at rate $s\beta_j y_j$ with $s\ge 0$:

**Theorem (Nowak and May, 1994).** Under the hypotheses above, with dynamics $\dot x=k-ux-x\sum_i\beta_i y_i$ and $\dot y_i=y_i\bigl(\beta_i x-u-\alpha_i+s\beta_i\sum_{j<i}y_j-s\sum_{j>i}\beta_j y_j\bigr)$, a strain $j>i$ invades the equilibrium where only strain $i$ circulates, at which $x_i^*=(u+\alpha_i)/\beta_i$ and $y_i^*=k/(u+\alpha_i)-u/\beta_i$ with $R_i>1$, if and only if

$$
\beta_j\bigl(x_i^*+s\,y_i^*\bigr)>u+\alpha_j .
$$

For $s=0$ this reduces to $R_j>R_i$, so only the strain maximizing $R_0$ persists; for $s>0$ more virulent strains with smaller $R_0$ can invade, coexisting equilibria with several strains exist, and the evolutionarily stable level of virulence exceeds the $R_0$-maximizing one.

## Depends on

None.

## Proof depends on

- [$R_0$ as a threshold for the linearized infected subsystem](../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/is-hurwitz-sub-iff-r0-lt-one.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Superinfection model with ordered virulences and its single-strain equilibria.
2. Linearization in the direction of a more virulent strain and the invasion criterion.
3. Coexistence equilibria with several strains and the upward shift of evolutionarily stable virulence.

## Sources

- [M. A. Nowak and R. M. May, *Superinfection and the evolution of parasite virulence*, Proceedings of the Royal Society B 255 (1994), 81-89](https://doi.org/10.1098/rspb.1994.0012)
