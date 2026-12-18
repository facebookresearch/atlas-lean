# Fung-Sobin sheet-flow theory of alveolar blood flow

Treating alveolar capillaries as a compliant sheet whose thickness grows linearly with transmural pressure, Fung and Sobin showed that blood flow is proportional to the difference of the fourth powers of the sheet thickness at its arteriolar and venular edges.

Let the alveolar capillary bed be a sheet of width $W>0$ and length $L>0$ in which blood of viscosity $\mu>0$ flows by Hele-Shaw lubrication, with flux per unit width $q=-\frac{h^3}{\mu kf}\frac{dp}{dx}$ for geometric factors $k,f>0$, and with sheet thickness $h=h_0+\alpha(p-p_A)$ for $p\ge p_A$, where $p_A$ is alveolar pressure and $h_0,\alpha>0$. Let the arteriolar pressure exceed $p_A$, with thicknesses $h_a$ at the arteriolar edge and $h_v$ at the venular edge.

**Theorem (Fung and Sobin, 1969).** Under the hypotheses above the steady flow is

$$
Q=\frac{W}{4\mu kf\alpha L}\bigl(h_a^4-h_v^4\bigr),
$$

and when venous pressure is below $p_A$ the sheet collapses to $h_0$ at its outlet, so $h_v=h_0$ and $Q$ is independent of venous pressure.

## Depends on

None.

## Proof depends on

- [Vessel resistance under Poiseuille's law scales as the inverse fourth power of the radius](../vessel-resistance-under-poiseuille-s-law.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Hele-Shaw lubrication flow in a compliant alveolar sheet held by posts
2. Linear compliance of sheet thickness with transmural pressure and integration along the sheet
3. Fourth-power flow law and the sheet-flow waterfall regime when venous pressure falls below alveolar pressure

## Sources

- [Y. C. Fung and S. S. Sobin, *Theory of sheet flow in lung alveoli*, J. Appl. Physiol. 26 (1969), 472-488](https://doi.org/10.1152/jappl.1969.26.4.472)
