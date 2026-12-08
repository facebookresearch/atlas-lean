# Glomerular filtration Starling balance

The Deen–Robertson–Brenner glomerular ultrafiltration model couples local Starling hydrostatic–oncotic fluid flux along the glomerular capillary length to plasma protein mass conservation.

**Definition.** Parametrize an idealized glomerular capillary by dimensionless axial distance $x \in [0, 1]$ from afferent ($x = 0$) to efferent ($x = 1$) arteriole. Fix positive ultrafiltration coefficient $K_f > 0$, constant transcapillary hydrostatic pressure difference $\Delta P = P_{GC} - P_{BS} > 0$, entering plasma flow $Q_p(0) > 0$, entering plasma protein concentration $C_p(0) > 0$, and a strictly increasing $C^1$ oncotic pressure law $\Pi : (0, \infty) \to (0, \infty)$ satisfying $\Pi(C_p(0)) < \Delta P$ and zero protein permeability across the glomerular barrier. The **Deen–Robertson–Brenner Starling balance** for positive axial plasma flow $Q_p(x) > 0$ and protein concentration $C_p(x)$ on $[0, 1]$ is

$$\frac{dQ_p}{dx}(x) = -K_f\,\bigl(\Delta P - \Pi(C_p(x))\bigr), \qquad Q_p(x)\,C_p(x) = Q_p(0)\,C_p(0).$$

For a solution on $[0, 1]$, the **single-nephron glomerular filtration rate** and **filtration fraction** are defined by

$$\mathrm{SNGFR} = Q_p(0) - Q_p(1), \qquad \mathrm{FF} = \frac{\mathrm{SNGFR}}{Q_p(0)}.$$

The expression of $\mathrm{SNGFR}$ as an integral of the net filtration pressure is stated in [Deen–Robertson–Brenner Starling balance](deen-robertson-brenner-starling-balance.md).

## Depends on

None.

## Proof depends on

None.

## Sources

- W. M. Deen, C. R. Robertson, and B. M. Brenner, "A model of glomerular ultrafiltration in the rat", *American Journal of Physiology* 223(5) (1972), 1178–1183 (Starling balance and protein conservation along a glomerular capillary), <https://doi.org/10.1152/ajplegacy.1972.223.5.1178>.
- J. Keener and J. Sneyd, *Mathematical Physiology II: Systems Physiology*, 2nd ed., Springer (2009), Chapter 17 (glomerular ultrafiltration model), <https://doi.org/10.1007/978-0-387-79388-7>.
