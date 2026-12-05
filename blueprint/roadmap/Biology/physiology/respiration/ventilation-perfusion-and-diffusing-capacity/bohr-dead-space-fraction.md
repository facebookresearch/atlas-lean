# Bohr dead-space fraction

Steady-state carbon dioxide conservation across a single breath determines the Bohr dead-space fraction directly from the fractional dilution between alveolar and mixed-expired carbon dioxide partial pressures.

**Theorem (Bohr's dead-space equation).** Consider a breath of tidal volume $V_T > 0$ partitioned into dead-space volume $V_D \in [0, V_T)$ and alveolar gas-exchanging volume $V_A = V_T - V_D > 0$ as in [minute and alveolar ventilation](../minute-and-alveolar-ventilation.md). Assume inspired gas contains zero $\mathrm{CO}_2$, dead-space gas undergoes no gas exchange, and all expired $\mathrm{CO}_2$ originates from alveolar gas at partial pressure $P_{A\mathrm{CO}_2} > 0$, producing mixed-expired partial pressure $P_{E\mathrm{CO}_2}$ satisfying the mass balance $V_T P_{E\mathrm{CO}_2} = V_A P_{A\mathrm{CO}_2}$. Then

$$\frac{V_D}{V_T} = \frac{P_{A\mathrm{CO}_2} - P_{E\mathrm{CO}_2}}{P_{A\mathrm{CO}_2}} = 1 - \frac{P_{E\mathrm{CO}_2}}{P_{A\mathrm{CO}_2}}.$$

Moreover, $0 < P_{E\mathrm{CO}_2} \le P_{A\mathrm{CO}_2}$, with $V_D / V_T = 0$ if and only if $P_{E\mathrm{CO}_2} = P_{A\mathrm{CO}_2}$.

**Proof sketch.** Substituting $V_A = V_T - V_D$ into $V_T P_{E\mathrm{CO}_2} = V_A P_{A\mathrm{CO}_2}$ gives $V_D P_{A\mathrm{CO}_2} = V_T(P_{A\mathrm{CO}_2} - P_{E\mathrm{CO}_2})$. Dividing both sides by $V_T P_{A\mathrm{CO}_2} > 0$ yields the Bohr ratio. Since $0 < V_A \le V_T$ and $P_{A\mathrm{CO}_2} > 0$, we have $P_{E\mathrm{CO}_2} = (V_A/V_T) P_{A\mathrm{CO}_2}$, hence $0 < P_{E\mathrm{CO}_2} \le P_{A\mathrm{CO}_2}$, with equality iff $V_A = V_T$, i.e. $V_D = 0$.

## Remarks

Replacing alveolar $P_{A\mathrm{CO}_2}$ by arterial $P_{a\mathrm{CO}_2}$ gives Enghoff's modification for physiological dead space, which equals Bohr's formula when alveolar and arterial $\mathrm{CO}_2$ tensions equilibrate without shunt or ventilation–perfusion mismatch.

## Depends on

- [Minute ventilation and alveolar ventilation](../minute-and-alveolar-ventilation.md)

## Proof depends on

- [Minute ventilation and alveolar ventilation](../minute-and-alveolar-ventilation.md)

## Sources

- J. B. West, *Respiratory Physiology: The Essentials*, 9th ed., Lippincott Williams & Wilkins (2012), Chapter 2 (Bohr's dead-space equation), <https://www.worldcat.org/oclc/744517226>.
- J. Keener and J. Sneyd, *Mathematical Physiology II: Systems Physiology*, 2nd ed., Springer (2009), Chapter 14 (dead space and alveolar gas mass balance), <https://doi.org/10.1007/978-0-387-79388-7>.
