# West zones and the Permutt-Riley vascular waterfall

Pulmonary vessels act as Starling resistors: flow is zero when alveolar pressure exceeds arterial pressure, is driven by arterial minus alveolar pressure independently of venous pressure in between (the waterfall), and by arterial minus venous pressure otherwise.

Let a pulmonary vessel at depth $h$ below the lung apex have arterial pressure $P_a(h)=P_a(0)+\rho gh$, venous pressure $P_v(h)=P_v(0)+\rho gh$ with $P_a\ge P_v$, and uniform alveolar pressure $P_A$, and let it collapse when its internal pressure is below $P_A$ and have fixed resistance $R>0$ when open.

**Theorem (Permutt and Riley, 1963; West, Dollery and Naimark, 1964).** Under the hypotheses above the steady flow is

$$
Q(h)=\begin{cases}0,&P_A\ge P_a(h)\ \text{(zone 1)},\\(P_a(h)-P_A)/R,&P_a(h)>P_A\ge P_v(h)\ \text{(zone 2)},\\(P_a(h)-P_v(h))/R,&P_v(h)>P_A\ \text{(zone 3)}.\end{cases}
$$

Hence $Q$ is independent of $P_v$ in zone 2, increases linearly with depth at rate $\rho g/R$ there, and is constant in zone 3; the increase of flow observed within zone 3 requires vessel distension or recruitment, which this fixed-resistance model omits.

## Depends on

None.

## Proof depends on

- [Vessel resistance under Poiseuille's law scales as the inverse fourth power of the radius](../vessel-resistance-under-poiseuille-s-law.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Pressure-flow relation of a collapsible vessel exposed to alveolar pressure (Starling resistor)
2. Case analysis of the three orderings of arterial, alveolar and venous pressures
3. Hydrostatic gradients and the vertical flow profile: zero in zone 1, increasing in zone 2 and constant in zone 3 for fixed resistance

## Sources

- [J. B. West, C. T. Dollery and A. Naimark, *Distribution of blood flow in isolated lung; relation to vascular and alveolar pressures*, J. Appl. Physiol. 19 (1964), 713-724](https://doi.org/10.1152/jappl.1964.19.4.713)
- [S. Permutt and R. L. Riley, *Hemodynamics of collapsible vessels with tone: the vascular waterfall*, J. Appl. Physiol. 18 (1963), 924-932](https://doi.org/10.1152/jappl.1963.18.5.924)
