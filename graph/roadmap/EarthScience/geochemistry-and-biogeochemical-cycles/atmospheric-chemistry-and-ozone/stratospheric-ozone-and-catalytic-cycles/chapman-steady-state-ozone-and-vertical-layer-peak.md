# Chapman fast-partition steady-state ozone equilibrium

The Chapman mechanism has exactly one positive steady state, with ozone the positive root of $J_3y^2 + Py - AP/k_4 = 0$; where $P/(J_3y) \ll 1$ it is approximated by the fast-partition equilibrium $[\mathrm{O_3}] = [\mathrm{O_2}]\sqrt{J_2k_2[M]/(J_3k_4)}$, with $[\mathrm{O}]/[\mathrm{O_3}] = J_3/(k_2[\mathrm{O_2}][M])$.

**Setting.** Use the Chapman reactions R1–R4 with rate coefficients $J_2, J_3, k_2, k_4 > 0$ and fixed $[\mathrm{O_2}], [M] > 0$, and write

$$
x = [\mathrm{O}], \qquad y = [\mathrm{O_3}], \qquad A = k_2[\mathrm{O_2}][M], \qquad P = J_2[\mathrm{O_2}],
$$

so that the rate equations read $x' = 2P - Ax + J_3y - k_4xy$ and $y' = Ax - J_3y - k_4xy$. The *fast-partition reduction* replaces the ozone balance by the balance of the fast R2–R3 exchange, $Ax = J_3y$, and keeps the odd-oxygen balance $2P = 2k_4xy$.

**Theorem.**

(1) *Full steady state.* The Chapman equations have exactly one steady state with $x, y > 0$. In it $k_4xy = P$, $x = (J_3y + P)/A$, and

$$
y = \frac{-P + \sqrt{P^2 + 4J_3AP/k_4}}{2J_3}.
$$

(2) *Fast-partition equilibrium.* The reduced system has exactly one solution with $x, y > 0$:

$$
\frac{x}{y} = \frac{J_3}{A} = \frac{J_3}{k_2[\mathrm{O_2}][M]}, \qquad y_r = \sqrt{\frac{AP}{J_3k_4}} = [\mathrm{O_2}]\sqrt{\frac{J_2\,k_2\,[M]}{J_3\,k_4}}.
$$

It satisfies $y < y_r$, and with $\epsilon = P/(J_3y_r)$, $y/y_r = (-\epsilon + \sqrt{\epsilon^2 + 4})/2 \to 1$ as $\epsilon \to 0$.

*Proof.* (1) Adding the two rate equations gives $2P - 2k_4xy = 0$ at a steady state, so $k_4xy = P$; the ozone equation then gives $Ax = J_3y + P$. Substituting $x = P/(k_4y)$ gives $k_4J_3y^2 + k_4Py - AP = 0$, whose product of roots is negative, so it has exactly one positive root, and then $x = P/(k_4y) > 0$. (2) $Ax = J_3y$ gives $x = J_3y/A$, and substituting into $P = k_4xy$ gives $y^2 = AP/(J_3k_4)$, with exactly one positive root. From (1), $J_3y^2 = AP/k_4 - Py < AP/k_4 = J_3y_r^2$, and dividing the quadratic by $J_3y_r^2$ gives $(y/y_r)^2 + \epsilon\,(y/y_r) - 1 = 0$.

**Validity and the vertical profile.** The fast-partition formula is accurate at heights where $P/(J_3y_r) = \sqrt{J_2k_4/(J_3k_2[M])} \ll 1$. In an isothermal atmosphere with $[M] = n_0e^{-z/H}$, $[\mathrm{O_2}] = f[M]$, and $J_2$ attenuated by the overhead $\mathrm{O_2}$ column with a single effective cross section, write $n = [M]$ and $\tau_s = an$ for the slant $\mathrm{O_2}$ optical depth ($a > 0$). This ratio is then proportional to $n^{-1/2}e^{-an/2}$ at fixed $J_3$ and grows without bound as $n \to 0$, so the reduction fails high in the atmosphere even in sunlight. The odd-oxygen production $2J_2[\mathrm{O_2}] \propto n\,e^{-an}$ is the Chapman production profile of atmospheric radiation, with its interior peak at unit slant optical depth when $\tau_s(0) > 1$. Inserting it into $y_r$ gives a density profile proportional to $n^{3/2}e^{-an/2}$, whose logarithmic derivative in height is $(\tau_s - 3)/(2H)$; it has an interior maximum, where $\tau_s = 3$, exactly when $\tau_s(0) > 3$, and otherwise its maximum is at the surface.

**Comparison with observation.** The model reproduces the existence and rough altitude of the ozone layer but overestimates ozone, because it omits the catalytic sinks of odd oxygen and, in the lower stratosphere, transport. Holding $J_3$ fixed is not the cause: $y_r \propto J_3^{-1/2}$, and in the full model $dy/dJ_3 = -y^2/(2J_3y + P) < 0$, so the attenuation of $J_3$ by overlying ozone would raise the computed ozone rather than lower it.

## Depends on

- [Chapman pure-oxygen mechanism and odd-oxygen family](chapman-oxygen-only-stratospheric-ozone-mechanism.md)

## Proof depends on

- [Chapman pure-oxygen mechanism and odd-oxygen family](chapman-oxygen-only-stratospheric-ozone-mechanism.md)

## Sources

- D. J. Jacob, Introduction to Atmospheric Chemistry, Princeton University Press (1999), Section 10.1; digital edition [DOI:10.1515/9781400841547](https://doi.org/10.1515/9781400841547)
- G. Brasseur and S. Solomon, Aeronomy of the Middle Atmosphere, 3rd ed., Springer (2005), Section 5.2, [DOI:10.1007/1-4020-3824-0](https://doi.org/10.1007/1-4020-3824-0)
