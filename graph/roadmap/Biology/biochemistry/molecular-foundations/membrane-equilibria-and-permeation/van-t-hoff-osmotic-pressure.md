# Van 't Hoff osmotic pressure of dilute solutions

For a solution separated from pure solvent by a membrane permeable only to solvent, the equilibrium osmotic pressure obeys the van 't Hoff limiting law $\Pi/(cRT)\to1$ as the solute particle concentration $c\to0^+$; with mass concentration $C$ this gives the molar mass as the $C\to0$ limit of $RTC/\Pi$.

**Setting.** A solution and pure solvent at the same temperature $T>0$ are separated by a semipermeable membrane that passes solvent but retains every solute species (no leakage). At equilibrium the solution side is at a higher pressure by the osmotic pressure $\Pi$ (for example a hydrostatic head $\Pi=\rho gh$). Solute particles are counted as they exist in solution (association or ion dissociation changes the count and is excluded unless accounted for).

**Statement.**

1. *Ideal-solution relation.* If the solvent behaves ideally (chemical potential $\mu_A=\mu_A^\circ+RT\ln x_A$ with solvent mole fraction $x_A$) and its molar volume $\bar V_A$ is independent of pressure, then exactly

$$\Pi\,\bar V_A=-RT\ln x_A .$$

2. *Van 't Hoff limiting law.* Under the assumptions of item 1, with a regular dilute limit of the solvent molar volume, as the solute particle concentration $c$ (moles of solute particles per unit volume) tends to zero,

$$\frac{\Pi}{cRT}\to1,\qquad\text{that is}\qquad \Pi=cRT\,\big(1+o(1)\big).$$

For a single solute of molar mass $M$ at mass concentration $C$, $c=C/M$, and $1/M=\lim_{C\to0^+}\Pi/(RTC)$. For a fixed-composition mixture of retained species with mass concentrations $C_i$, the same limit gives the number-average molar mass $M_n=\sum_iC_i\big/\sum_i(C_i/M_i)$.

3. *Osmotic virial expansion.* For solutions modelled by an osmotic virial expansion, the reduced osmotic pressure is written as

$$\frac{\Pi}{RTC}=\frac{1}{M}\left(1+B_2'C+B_3'C^2+\cdots\right),$$

where $B_2'$ has units of reciprocal mass concentration and $B_3'$ of its square; the coefficients are empirical properties of a given solute–solvent pair.

## Context

Undergraduate physical chemistry for the life sciences. Osmometry is a classical method for macromolecular molar mass, and osmotic pressure differences drive water flux across membranes, as in the [reverse-osmosis flux law](../../../../Physics/fluid-mechanics/filtration-and-sedimentation/membrane-flux-with-a-reflection-coefficient.md). Osmotic swelling of hydrogels is a related application outside this page.

## Depends on

- [Mole fraction of a component](../../../../Chemistry/amounts-and-stoichiometry/amount-of-substance-and-molar-mass/mole-fraction.md)
- [Molar mass of a sample](../../../../Chemistry/amounts-and-stoichiometry/amount-of-substance-and-molar-mass/molar-mass.md)
- [Ideal-solution solvent chemical potential](ideal-solution-solvent-chemical-potential.md)

## Proof depends on

- [Chemical potential from the entropy](../../../../Chemistry/chemical-thermodynamics/fundamental-relation-of-thermodynamics/chem-pot.md)
- [Isothermal chemical-potential increment at constant molar volume](isothermal-chemical-potential-increment-at-constant-molar-volume.md)

## Expansion


At solvent equilibrium, evaluate the ideal-solution mixing relation on the solution side at pressure $p+\Pi$ and compare with the pure solvent at pressure $p$. The constant-volume pressure-increment lemma gives $\bar V_A\Pi$ for the change in pure-solvent chemical potential, assuming the isothermal pressure-derivative identity. This increment balances $-RT\ln x_A$, giving item 1. Gutow (§1.8, “Derivation of osmotic pressure equation form,” p. 11) then uses the first-order logarithm approximation and identifies $x_B/\bar V_A$ with $c$ in the dilute limit, where $x_B=1-x_A$ is the total solute mole fraction. The number average follows because each retained particle contributes independently to $c$ at leading order. What remains is a thermodynamic justification of the pressure-derivative identity, an explicit bound for the logarithm remainder, and a dilute-volume hypothesis that implies $x_B/\bar V_A=c(1+o(1))$. A relative error of order $O(c)$ rather than $o(1)$ follows if the solution molar volume $V/(n_A+n_B)$ divided by the pure-solvent molar volume $\bar V_A$ is $1+O(c)$, since $x_B/c=V/(n_A+n_B)$.

## Sources

- J. Gutow, *Chem 370: Physical Chemistry 1 – Thermodynamics*, LibreTexts (University of Wisconsin Oshkosh), Section 1.8 "Colligative Properties", subsections "Osmotic Pressure and Osmotic Virial Coefficients" (the displayed relations $\Pi=\rho gh$, $\Pi=cRT$, the limit $\Pi/(RTC)\to1/M$ written there with the symbol $M_w$, and the virial expansion) and "Derivation of osmotic pressure equation form" (the chemical-potential derivation ending in $x_BRT=\bar V\Pi$) (read at [chem.libretexts.org](https://chem.libretexts.org/Courses/University_of_Wisconsin_Oshkosh/Chem_370%3A_Physical_Chemistry_1_-_Thermodynamics_%28Gutow%29/01%3A_Thermodynamics/1.08%3A_Colligative_Properties)).
- Penn State College of Earth and Mineral Sciences, *MATSE 202: Introduction to Polymer Materials*, course text, section "Osmometry" (read at [courses.ems.psu.edu](https://courses.ems.psu.edu/matse202/book/export/html/711)): osmotic pressure as a colligative property that counts solute molecules, and the zero-concentration intercept of the reduced osmotic pressure as the measure of the number-average molar mass $\bar M_n$.
