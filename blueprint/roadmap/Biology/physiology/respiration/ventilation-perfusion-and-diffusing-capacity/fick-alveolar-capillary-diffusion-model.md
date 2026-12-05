# Fick alveolar–capillary diffusion model

The Bohr-integration capillary gas-exchange ODE describes the axial rise of dissolved and bound gas content along a pulmonary capillary driven by Fick diffusion across the alveolar–capillary membrane.

**Definition.** Parametrize a pulmonary capillary by normalized axial distance $x \in [0, 1]$ from venous entry ($x = 0$) to arterial exit ($x = 1$). Fix constant pulmonary blood flow $\dot{Q} > 0$, constant alveolar gas partial pressure $P_A > 0$, membrane diffusing capacity $D_L > 0$ (uniform along the capillary), mixed-venous gas content $C_{\bar{v}} \ge 0$ corresponding to tension $P_{\bar{v}} < P_A$, and a strictly increasing $C^1$ blood gas-dissociation law $C = \Phi(P)$ with inverse $P = \Phi^{-1}(C)$. The **Fick alveolar–capillary diffusion model** (Bohr integration equation) is the autonomous scalar ODE

$$\dot{Q}\,\frac{dC}{dx}(x) = D_L\,\bigl(P_A - \Phi^{-1}(C(x))\bigr), \qquad C(0) = C_{\bar{v}}, \qquad x \in [0, 1].$$

For a physically dissolved inert gas (or linearized uptake regime) obeying Henry's law $C = \beta P$ with constant blood solubility (capacitance coefficient) $\beta > 0$, the model reduces to the constant-coefficient linear ODE

$$\beta\,\dot{Q}\,\frac{dP}{dx}(x) = D_L\,\bigl(P_A - P(x)\bigr), \qquad P(0) = P_{\bar{v}}.$$

## Depends on

- [Oxygen content of blood](../oxygen-content-of-blood.md)

## Proof depends on

None.

## Sources

- J. Piiper and P. Scheid, "Model for capillary-alveolar equilibration with special reference to $\mathrm{O}_2$ uptake in hypoxia", *Respiration Physiology* 46(3) (1981), 193–208, Section 2 (Bohr integration ODE), <https://doi.org/10.1016/0034-5687(81)90121-3>.
- J. B. West, *Respiratory Physiology: The Essentials*, 9th ed., Lippincott Williams & Wilkins (2012), Chapter 3 (Fick's law and pulmonary capillary diffusion), <https://www.worldcat.org/oclc/744517226>.
