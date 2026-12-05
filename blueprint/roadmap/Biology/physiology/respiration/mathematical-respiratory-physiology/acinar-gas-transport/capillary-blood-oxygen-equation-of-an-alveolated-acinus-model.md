# Capillary blood oxygen equation of an alveolated-acinus model

In a model of oxygen transport and uptake in the pulmonary acinus, capillary blood next to an acinar element enters
with the mixed venous oxygen partial pressure $P_v$ and stays for one red-cell transit time $t_T$, after which it is
replaced by new blood with partial pressure $P_v$. During one transit, $0 \le t \le t_T$, and for a given air-side partial
pressure $P_AO_2(t)$, the oxygen partial pressure $P_bO_2(t)$ of this blood solves

$$\frac{dP_bO_2}{dt} = \frac{T_t(P_bO_2)}{V_b\, \sigma}\Bigl(1 + \frac{4\, Hb}{\sigma}\, S_{O_2}'(P_bO_2)\Bigr)^{-1}\bigl(P_AO_2(t) - P_bO_2\bigr), \qquad P_bO_2(0) = P_v ,$$

where the transfer factor depends on the blood partial pressure through the rate of oxygen uptake by whole blood:

$$T_t(P) = \Bigl(\frac{\tau_h}{\rho\, \phi\, S_A} + \frac{1}{V_b\, \theta(P)}\Bigr)^{-1}, \qquad \theta(P) = K_c'\, \sigma\, \bigl(1 - S_{O_2}(P)\bigr)\, \kappa\, Hb .$$

Here $V_b$ is the capillary blood volume, $\sigma$ the solubility of oxygen in blood, $Hb$ the hemoglobin concentration in
whole blood, $\tau_h$ the harmonic mean barrier thickness, $\rho$ Krogh's permeation coefficient, $\phi$ a surface correction
factor, $S_A$ the gas exchange surface area, $K_c'$ the forward reaction velocity of oxygen with deoxyhemoglobin and $\kappa$
the oxygen-carrying capacity of hemoglobin, all positive; $S_{O_2}$ is the oxyhemoglobin saturation, a given increasing,
continuously differentiable function of $P_bO_2$ with values in $[0, 1)$, $P_v > 0$ and $t_T > 0$, and $P_AO_2$ is a given
continuous function on $[0, t_T]$ (the positivity of the parameters, the range and smoothness of $S_{O_2}$ and the continuity
of $P_AO_2$ are page restrictions; the source uses the Kelman equations for $S_{O_2}$, compare the
[oxygen–hemoglobin dissociation curve](<../../oxygen-hemoglobin-dissociation-curve.md>)). The equation expresses that
blood oxygen, dissolved plus bound to hemoglobin, of the same form as the
[oxygen content of blood](<../../oxygen-content-of-blood.md>), is gained at the rate $T_t(P_bO_2)\,(P_AO_2 - P_bO_2)$. The source repeats this
for each successive transit, every new blood volume starting at $P_v$.

In the source this equation is coupled to an air-side advection–diffusion equation along the acinar airways through the
exchange flux per unit length $Q_S = T_t(P_bO_2)\,(P_AO_2 - P_bO_2)$; that coupled transport model is not stated here.

## Depends on

## Proof depends on

## Sources

- A. J. Swan and M. H. Tawhai, "Evidence for minimal oxygen heterogeneity in the healthy human pulmonary acinus", *Journal of Applied Physiology* 110(2) (2011), 528–537, <https://doi.org/10.1152/japplphysiol.00888.2010>; published version (PubMed Central <https://pmc.ncbi.nlm.nih.gov/articles/PMC3043789/>), Methods, "Gas exchange": Equation 2 (blood oxygen equation, after Ben-Tal), Equation 3 (exchange flux per unit length), Equation 4 (transfer factor, after Weibel and coauthors), Equation 5 ($\theta$, after Staub and coauthors) and the paragraph after Equation 2 (blood moves into the capillary bed instantaneously, remains stationary for the transit time of the red blood cell, and is then replaced by new blood with $P_bO_2$ equal to mixed venous blood); Appendix A, Equations 11–15 (derivation of Equation 2 from the dissolved and bound oxygen content and the flux $T_t(P_bO_2)\,(P_AO_2 - P_bO_2)$, and the remark that the erythrocyte component of $T_t$ is a function of the saturation, so that $T_t$ decreases as blood $P_bO_2$ increases). The paper's numerical finding of small intra-acinar oxygen heterogeneity is not stated here.
