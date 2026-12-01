# Oxygen transport and uptake model of an alveolated acinus

The acinar airways are one-dimensional elements, each a straight duct of cross-sectional area $A_i$ surrounded by a
sleeve of alveoli, with total cross-sectional area $A_o \ge A_i$ of duct plus sleeve; radial and rotational flow are
neglected and radial diffusion into the alveoli is instantaneous. Along each element, with axial coordinate $x$, axial
air velocity $u$ and binary diffusion coefficient $D > 0$ of oxygen in nitrogen, the oxygen concentration $c$ satisfies

$$A_o \frac{\partial c}{\partial t} = -A_i\, u\, \frac{\partial c}{\partial x} + A_i\, D\, \frac{\partial^2 c}{\partial x^2} - Q_S ,$$

and the alveolar oxygen partial pressure is $P_AO_2 = c\, V_m (P_{atm} - P_{H_2O})$, with $V_m$ the molar volume of oxygen.
The exchange term $Q_S$ is the oxygen flux per unit length from the alveolar air into the capillary blood,

$$Q_S = T_t\,\bigl(P_AO_2 - P_bO_2\bigr), \qquad T_t = \Bigl(\frac{\tau_h}{\rho\, \phi\, S_A} + \frac{1}{V_b\, \theta}\Bigr)^{-1}, \qquad \theta = K_c'\, \sigma\, (1 - S_{O_2})\, \kappa\, Hb,$$

and the capillary blood, whose oxygen content is the dissolved plus the hemoglobin-bound oxygen, of the same form as the
[oxygen content of blood](<../../oxygen-content-of-blood.md>), gains oxygen at that rate, so that its partial pressure $P_bO_2$ evolves by

$$\frac{dP_bO_2}{dt} = \frac{T_t}{V_b\, \sigma}\Bigl(1 + \frac{4\, Hb}{\sigma} \frac{dS_{O_2}}{dP_bO_2}\Bigr)^{-1}\bigl(P_AO_2 - P_bO_2\bigr),$$

where $\tau_h$ is the harmonic mean barrier thickness, $\rho$ Krogh's permeation coefficient, $\phi$ a surface correction
factor, $S_A$ the exchange surface area, $V_b$ the capillary blood volume, $K_c'$ the reaction velocity of oxygen with
deoxyhemoglobin, $\sigma$ the solubility of oxygen in blood, $\kappa$ the oxygen-carrying capacity of hemoglobin, $Hb$ the
hemoglobin concentration and $S_{O_2} \in [0, 1)$ the oxyhemoglobin saturation, a given increasing, continuously differentiable function of $P_bO_2$ (the source
uses the Kelman equations; compare the [oxygen–hemoglobin dissociation curve](<../../oxygen-hemoglobin-dissociation-curve.md>)). The parameters $A_i$, $A_o$, $D$, $V_m$, $\tau_h$, $\rho$, $\phi$, $S_A$, $V_b$, $K_c'$, $\sigma$, $\kappa$ and $Hb$ are positive and
$P_{atm} > P_{H_2O}$, so that every denominator above is positive; at $S_{O_2} = 1$ the formula for $T_t$ is undefined
($\theta = 0$), and its limit as $S_{O_2} \to 1^-$ is $T_t = 0$, which this page does not adopt as part of the model. These
conditions are page restrictions, not statements of the source. Blood enters each capillary segment as mixed venous blood, stays for one red-cell transit time
and is then replaced; perfusion and capillary volume are proportional to the local exchange surface. The acinar elements
are joined to a symmetric conducting airway tree, breathing is a constant-flow step waveform, and element volumes change
in proportion to their share of the acinar volume.

## Depends on

## Proof depends on

## Sources

- A. J. Swan and M. H. Tawhai, "Evidence for minimal oxygen heterogeneity in the healthy human pulmonary acinus", *Journal of Applied Physiology* 110(2) (2011), 528–537, <https://doi.org/10.1152/japplphysiol.00888.2010>; PubMed Central full text of the published article, read as the PMC article page with MathML (cached) read at <https://pmc.ncbi.nlm.nih.gov/articles/PMC3043789/>, Methods: acinar and conducting airway geometry, "Air-side advection and diffusion" (Equation 1 after Paiva and Scherer and coauthors, the concentration–pressure relation and the volume-change rule), "Gas exchange" (Equations 2–5: blood oxygen equation after Ben-Tal, exchange term, transfer factor after Weibel and coauthors, uptake rate after Staub and coauthors), "Intra-acinar perfusion" and "Solution methodology". The components are taken from the cited earlier work; the paper's contribution is their combination on an anatomically based acinus and the numerical finding of small intra-acinar oxygen heterogeneity, which is not stated here as a result. Sign of the exchange term: Equation 1 is printed with $+Q_S$, but Appendix A states that "Eq. 3 gives the flux of O2 molecules from the alveolar air" and sets that flux equal to the rate of gain of oxygen in the blood (Equations 13–15). With $Q_S = T_t(P_AO_2 - P_bO_2)$ the flux out of the air, conservation of oxygen between air and blood requires the air equation to lose $Q_S$; the page therefore writes $-Q_S$ in the air equation, as settled by Appendix A, and records the printed $+Q_S$ here. The text after Equation 2 calls the air-side partial pressure $PaO_2$, the symbol the equations write $P_AO_2$; the air-side pressure is meant in both.
