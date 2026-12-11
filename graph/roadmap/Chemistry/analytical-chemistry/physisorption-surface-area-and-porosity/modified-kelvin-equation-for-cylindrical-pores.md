# Modified Kelvin equation for cylindrical pores

The modified Kelvin model estimates the equilibrium condensation pressure in a cylindrical pore. Its output is a relative pressure: a dimensionless ratio, not a pressure in pascals.

For real numerical inputs $\gamma,V_m,R,T,r_p,t_c$, define the modified Kelvin relative pressure by

$$
x_K=\exp\!\left(-\frac{2\gamma V_m}{RT(r_p-t_c)}\right).
$$

The quotient in the exponent is defined to be zero if its denominator vanishes. This convention extends the formula to all real inputs; it is not a physical assumption about a pore.

## Remarks

**Physical model.** Let $r_p$ be the cylindrical pore radius and $t_c$ the thickness of the multilayer film already adsorbed on its walls, with $0\le t_c<r_p$ (both in m). Let $\gamma>0$ be the bulk liquid surface tension (J/m²), $V_m>0$ its molar volume (m³/mol), $R>0$ the molar gas constant (J/(mol·K)), and $T>0$ the absolute temperature (K). Both $2\gamma V_m$ and $RT(r_p-t_c)$ have units J·m/mol, so their ratio is dimensionless.

At a temperature below the critical point of the adsorptive, $p^\circ>0$ denotes its saturation vapour pressure at $T$, not a standard-state pressure. If $p>0$ is the equilibrium gas pressure at pore condensation, Thommes et al. (§§4.1 and 7.2, Eq. (7)) model the shift from bulk coexistence by

$$
\ln(p/p^\circ)=-\frac{2\gamma V_m}{RT(r_p-t_c)}.
$$

Here $p$ and $p^\circ$ are measured in the same units (Pa in SI). The logarithmic equation [holds exactly when $p=p^\circ x_K$](log-div-eq-iff-eq-kelvin-pressure.md). This equivalence is algebra; the assertion that the ratio estimates a condensation pressure is the model. Its meniscus curvature $2/(r_p-t_c)$ is prescribed, not determined by the cylindrical wall alone. If the film thickness is taken from a $t$-curve that depends on relative pressure, the model equation is implicit in that pressure.

**Consequences of the formula.** In the physical regime $x_K$ [lies in $(0,1)$](kelvin-rel-pressure-mem-ioo.md). For fixed fluid parameters it [increases with the effective radius](kelvin-rel-pressure-lt-of-effective-radi.md) $r_p-t_c$. Pore radius alone does not order the estimates when film thickness also varies: [a wider pore with a thicker film can have a lower estimated relative pressure](kelvin-rel-pressure-four-three-lt-three.md). For fixed positive $\gamma,V_m,R,T$ and fixed $t_c$, the formula [tends to zero as the effective radius approaches zero from above](tendsto-kelvin-rel-pressure-nhds-gt-zero.md). At $r_p=t_c$ the extended formula instead gives $x_K=1$ by convention; neither this value nor the one-sided limit describes a meniscus of zero radius.

**Limits of the estimate.** The macroscopic formula contains no contact-angle or metastability correction. In open-ended pores, metastability of the adsorbed multilayer can delay condensation; the adsorption branch of the resulting hysteresis loop is not in thermodynamic equilibrium (§4.3.1). Its observed condensation pressure need not equal the equilibrium estimate. For model mesoporous molecular sieves with pore diameters below about 10 nm, the report describes Kelvin-based sizing procedures such as BJH underestimating the pore size by about 20–30% (§7.2). This is an observation about pore-size estimates, not an error bound for relative pressure.

## Context

Graduate level. Kelvin-type analysis underlies the classical mesopore size distributions of porous solids, including mesoporous frameworks used for water capture.

## Sources

- M. Thommes, K. Kaneko, A. V. Neimark, J. P. Olivier, F. Rodriguez-Reinoso, J. Rouquerol and K. S. W. Sing, “Physisorption of gases, with special reference to the evaluation of surface area and pore size distribution (IUPAC Technical Report)”, *Pure and Applied Chemistry* 87 (2015), 1051–1069, [doi:10.1515/pac-2014-1117](https://doi.org/10.1515/pac-2014-1117). Section 4.1 defines the saturation-pressure reference for isotherms; §4.3.1 describes delayed condensation in open-ended pores. Section 7.2, Eq. (7), p. 1067, gives the cylindrical-pore relation and defines the film thickness. The same section discusses the thickness curve and the observed underestimate for narrow mesopores.
