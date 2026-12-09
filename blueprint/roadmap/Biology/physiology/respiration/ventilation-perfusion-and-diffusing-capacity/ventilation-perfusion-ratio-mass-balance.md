# Ventilation–perfusion mass-balance equation

In a steady-state gas-exchanging lung unit, equating net alveolar gas removal from ventilated air to net uptake into pulmonary capillary blood expresses the ventilation–perfusion ratio in terms of inspired, alveolar, and blood gas levels.

**Theorem.** Consider a homogeneous lung compartment receiving steady alveolar ventilation $\dot{V}_A > 0$ (at BTPS) and pulmonary capillary perfusion $\dot{Q} > 0$, with inspired oxygen partial pressure $P_{I\mathrm{O}_2} > 0$, alveolar oxygen partial pressure $P_{A\mathrm{O}_2} \in (0, P_{I\mathrm{O}_2})$, mixed-venous blood oxygen content $C_{\bar{v}\mathrm{O}_2} \ge 0$, and end-capillary blood oxygen content $C_{c'\mathrm{O}_2} > C_{\bar{v}\mathrm{O}_2}$ (evaluated at $P_{A\mathrm{O}_2}$ via the [oxygen content of blood](../oxygen-content-of-blood.md) under complete end-capillary equilibration). Assuming equal inspired and expired alveolar ventilation, writing $\kappa > 0$ for the unit-conversion constant relating STPD gas uptake to BTPS partial-pressure-times-ventilation (commonly $\kappa = 863\,\mathrm{mmHg}$ for blood content in $\mathrm{mL}/\mathrm{mL}$), and given a steady-state oxygen uptake rate $\dot{V}_{\mathrm{O}_2}$ with gas-side balance $\dot{V}_A\,(P_{I\mathrm{O}_2} - P_{A\mathrm{O}_2}) = \kappa\,\dot{V}_{\mathrm{O}_2}$ and blood-side Fick balance $\dot{V}_{\mathrm{O}_2} = \dot{Q}\,(C_{c'\mathrm{O}_2} - C_{\bar{v}\mathrm{O}_2})$, the **ventilation–perfusion mass-balance equation** holds:

$$\dot{V}_A\,\bigl(P_{I\mathrm{O}_2} - P_{A\mathrm{O}_2}\bigr) = \kappa\,\dot{Q}\,\bigl(C_{c'\mathrm{O}_2} - C_{\bar{v}\mathrm{O}_2}\bigr),$$

equivalently

$$\frac{\dot{V}_A}{\dot{Q}} = \frac{\kappa\,\bigl(C_{c'\mathrm{O}_2} - C_{\bar{v}\mathrm{O}_2}\bigr)}{P_{I\mathrm{O}_2} - P_{A\mathrm{O}_2}}.$$

## Expansion

Statement prerequisites:

- [Oxygen content of blood](../oxygen-content-of-blood.md)

## Sources

- J. B. West, *Respiratory Physiology: The Essentials*, 9th ed., Lippincott Williams & Wilkins (2012), Chapter 5 (ventilation–perfusion equation and steady-state gas mass balance).
- J. Keener and J. Sneyd, *Mathematical Physiology II: Systems Physiology*, 2nd ed., Springer (2009), Chapter 14 (ventilation–perfusion ratio), <https://doi.org/10.1007/978-0-387-79388-7>.
