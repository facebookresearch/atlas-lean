# Four-element inertial Windkessel model

The four-element Windkessel model augments the three-element arterial Windkessel with total arterial blood inertance $L > 0$ placed in parallel with the proximal characteristic impedance.

**Definition.** Fix positive constants $R > 0$ (peripheral resistance), $C > 0$ (total arterial compliance), $Z_c > 0$ (aortic characteristic impedance), and $L > 0$ (total arterial inertance), and let $Q : [0, \infty) \to \mathbb{R}$ be a continuous arterial inflow rate. In the **Stergiopulos–Westerhof–Westerhof four-element Windkessel**, total inflow $Q(t)$ splits across the parallel $(L, Z_c)$ inertial-resistive branch, with flow $Q_L(t)$ through the inertance and $Q(t) - Q_L(t)$ through $Z_c$, before entering the parallel $(R, C)$ compliance chamber at pressure $P_c(t)$:

$$L\,\frac{dQ_L}{dt} = Z_c\,(Q - Q_L), \qquad C\,\frac{dP_c}{dt} + \frac{P_c}{R} = Q, \qquad P = P_c + Z_c\,(Q - Q_L).$$

## Depends on

- [Two- and three-element Windkessel models](two-and-three-element-windkessel-models.md)

## Proof depends on

None.

## Sources

- N. Stergiopulos, B. E. Westerhof, and N. Westerhof, "Total arterial inertance as the fourth element of the Windkessel model", *American Journal of Physiology-Heart and Circulatory Physiology* 276(1) (1999), H81–H88 (parallel $L$–$Z_c$ four-element Windkessel model), <https://doi.org/10.1152/ajpheart.1999.276.1.H81>.
- N. Westerhof, J.-W. Lankhaar, and B. E. Westerhof, "The arterial Windkessel", *Medical & Biological Engineering & Computing* 47(2) (2009), 131–141, Section 2, <https://doi.org/10.1007/s11517-008-0359-2>.
