# Fick alveolar–capillary diffusion model

The Bohr-integration capillary gas-exchange ODE describes the axial rise of dissolved and bound gas content along a pulmonary capillary driven by Fick diffusion across the alveolar–capillary membrane.

**Definition.** Let $\dot{Q}$, $D_L$, $P_A$ and $C_{\bar{v}}$ be real numbers, $s$ a set of real numbers (pressures), and $\Phi$, $\Psi$, $C$ real functions of a real variable: a blood gas-dissociation law $C = \Phi(P)$, a function $\Psi$ used as its inverse, and a content profile $C$ along normalized axial distance $x \in [0, 1]$ from venous entry ($x = 0$) to arterial exit ($x = 1$). The profile $C$ solves the **Fick alveolar–capillary diffusion model** (Bohr integration equation) when $C$ maps $[0, 1]$ into $\Phi(s)$, $C(0) = C_{\bar{v}}$, and at every $x \in [0, 1]$ the function $C$ has, within $[0, 1]$ (one-sided at the endpoints), the derivative

$$\frac{dC}{dx}(x) = \frac{D_L\,\bigl(P_A - \Psi(C(x))\bigr)}{\dot{Q}},$$

with the convention $a / 0 = 0$, so that for $\dot{Q} = 0$ the derivative is $0$. The definition assumes no relation between $\Psi$ and $\Phi$ and no sign conditions on the parameters.

## Sources

- J. Piiper and P. Scheid, "Model for capillary-alveolar equilibration with special reference to $\mathrm{O}_2$ uptake in hypoxia", *Respiration Physiology* 46(3) (1981), 193–208, Section 2 (Bohr integration ODE), <https://doi.org/10.1016/0034-5687(81)90121-3>.
- J. B. West, *Respiratory Physiology: The Essentials*, 9th ed., Lippincott Williams & Wilkins (2012), Chapter 3 (Fick's law and pulmonary capillary diffusion).
