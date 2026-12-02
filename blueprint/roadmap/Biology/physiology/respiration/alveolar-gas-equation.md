# Alveolar gas equation

In steady state, let the inspired gas have oxygen fraction $F = F_{IO_2}$ with $0 < F < 1$ and contain no carbon
dioxide, and let $P = P_B - P_{H_2O} > 0$ be the barometric pressure corrected for saturated water vapor pressure. Let
$\dot V_A > 0$ be the expired and $\dot V_{AI}$ the inspired alveolar ventilation, $\dot V_{O_2} > 0$ the oxygen
uptake and $\dot V_{CO_2} > 0$ the carbon dioxide elimination rate, all volumes under the same conditions, and
$R = \dot V_{CO_2} / \dot V_{O_2}$ the respiratory exchange ratio. Assume the mass balances for oxygen and carbon
dioxide and the volume balance

$$\dot V_{AI} F P - \dot V_A P_{AO_2} = \dot V_{O_2} P, \qquad \dot V_A P_{ACO_2} = \dot V_{CO_2} P, \qquad \dot V_{AI} = \dot V_A + \dot V_{O_2} - \dot V_{CO_2},$$

where $P_{AO_2}$ and $P_{ACO_2}$ are the mixed alveolar partial pressures. Then

$$P_{AO_2} = F P - \frac{P_{ACO_2}}{R} - F P_{ACO_2} \left( 1 - \frac{1}{R} \right) = F P - P_{ACO_2} \left( F + \frac{1 - F}{R} \right).$$

The **simplified alveolar gas equation** $P_{AO_2} \approx F P - P_{ACO_2} / R$ drops the last term, which accounts
for the difference between inspired and expired alveolar ventilation. Since $F > 0$ and $P_{ACO_2} > 0$, the simplified
value equals the exact one exactly when $R = 1$, and is lower than it when $R < 1$.

Replacing $P_{ACO_2}$ by arterial $P_{aCO_2}$ is an additional approximation. The same mass-balance argument can be
applied to an individual compartment using that compartment's own ventilation, gas exchange and exchange ratio.
Using whole-lung $R$ and arterial $P_{aCO_2}$ to represent one ideal compartment in a heterogeneous lung is a separate
modeling step, not a consequence of these balances.

## Depends on

- [Minute ventilation and alveolar ventilation](minute-and-alveolar-ventilation.md), for $\dot V_A$

## Proof depends on

- [Alveolar carbon dioxide is inversely proportional to alveolar ventilation](alveolar-ventilation-equation.md), for $\dot V_{CO_2} P / \dot V_A = P_{ACO_2}$

## Sources

- P. J. Peyton, "A modal definition of ideal alveolar oxygen", *Physiological Reports* 11(16) (2023), e15787, <https://doi.org/10.14814/phy2.15787>; open-access text read at <https://pmc.ncbi.nlm.nih.gov/articles/PMC10447219/>, Equation 1 and Appendices 1A–1B (derivation of the alveolar gas equation from oxygen, carbon dioxide and inspired-volume balances; the term omitted in the simplified form; the corresponding compartment-specific equation and the use of arterial pressures and whole-lung exchange ratio for an ideal compartment).
