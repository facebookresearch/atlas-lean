# Two- and three-element Windkessel models

The two- and three-element Windkessel models represent the systemic arterial tree as lumped electrical-analogue circuits combining total arterial compliance, peripheral resistance, and proximal aortic characteristic impedance.

**Definition.** Let $Q : [0, \infty) \to \mathbb{R}$ be a continuous arterial inflow rate, and fix positive parameters: total peripheral resistance $R > 0$, total arterial compliance $C > 0$, and proximal aortic characteristic impedance $Z_c > 0$.

**Two-element Frank Windkessel.** Arterial pressure $P(t)$ (measured relative to venous pressure) satisfies the first-order linear ODE

$$C\,\frac{dP}{dt}(t) + \frac{P(t)}{R} = Q(t).$$

**Three-element Westerhof Windkessel.** Placing $Z_c$ in series with the parallel $(R, C)$ compliance-resistance chamber introduces chamber pressure $P_c(t)$ satisfying

$$C\,\frac{dP_c}{dt}(t) + \frac{P_c(t)}{R} = Q(t), \qquad P(t) = Z_c\,Q(t) + P_c(t).$$

Here $R$ aggregates downstream microvascular resistance (motivated in single vessels by [Poiseuille resistance](../vessel-resistance-under-poiseuille-s-law.md)), while $Z_c$ models the immediate wave-entry impedance of the proximal aorta.

## Depends on

- [Vessel resistance under Poiseuille's law scales as the inverse fourth power of the radius](../vessel-resistance-under-poiseuille-s-law.md)

## Proof depends on

None.

## Sources

- N. Westerhof, J.-W. Lankhaar, and B. E. Westerhof, "The arterial Windkessel", *Medical & Biological Engineering & Computing* 47(2) (2009), 131–141, Section 2 (two- and three-element Windkessel equations), <https://doi.org/10.1007/s11517-008-0359-2>.
- J. Keener and J. Sneyd, *Mathematical Physiology II: Systems Physiology*, 2nd ed., Springer (2009), Chapter 11 (lumped Windkessel arterial models), <https://doi.org/10.1007/978-0-387-79388-7>.
