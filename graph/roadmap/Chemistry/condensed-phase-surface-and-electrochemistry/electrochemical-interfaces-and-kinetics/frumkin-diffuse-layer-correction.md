# Frumkin Diffuse-Layer Correction to Electrode Kinetics

When the reacting species sits at the outer Helmholtz plane, Boltzmann equilibrium across the diffuse layer and the reduced effective driving force multiply the true rate constant by an explicit exponential in the outer-plane potential, so apparent kinetics depend on electrolyte concentration.

Consider the reduction $\mathrm{O}^{z}+ne^-\to\mathrm{R}$ of a reactant of charge number $z\in\mathbb{Z}$ at electrode potential $E$, temperature $T>0$, with $f=F/(RT)$. Let $\phi_2$ be the potential of the outer Helmholtz plane (OHP) relative to the bulk solution. Assume: (i) the reactant concentration at the OHP is in Boltzmann equilibrium with its bulk value $c_O$ just outside the diffuse layer, $c_O^{\mathrm{OHP}}=c_O\,e^{-zf\phi_2}$; (ii) the true cathodic rate constant depends on the potential difference between metal and reaction plane through $k^{t}(E-\phi_2)=k^0\exp[-\alpha nf(E-\phi_2-E^{0\prime})]$ with constants $k^0>0$, $\alpha\in(0,1)$; (iii) no specific adsorption. Then the reduction rate per unit area is $k_{app}(E)\,c_O$ with

$$
k_{app}(E)=k^{t}(E)\,\exp\!\big[(\alpha n-z)f\phi_2\big],\qquad k^{t}(E)=k^0\exp[-\alpha nf(E-E^{0\prime})].
$$

If moreover the supporting electrolyte is symmetric $z_e{:}z_e$ with bulk molar concentration $c_e>0$, solvent permittivity $\varepsilon$, and $\phi_2$ is given by Gouy–Chapman theory for electrode charge density $\sigma^M(E)$,

$$
\sigma^M=\sqrt{8\varepsilon RTc_e}\,\sinh\!\left(\frac{z_ef\phi_2}{2}\right),
$$

then $\phi_2$ depends on $c_e$, and whenever $\phi_2$ is differentiable in $E$ the apparent Tafel slope is

$$
\frac{d\ln k_{app}}{dE}=-\alpha nf+(\alpha n-z)f\,\frac{d\phi_2}{dE},
$$

whereas the corrected quantity $k_{app}\,e^{-(\alpha n-z)f\phi_2}$ depends on $E$ only.

## Context

The Frumkin correction explains why electron-transfer rates and Tafel plots depend on supporting-electrolyte concentration and reactant charge, and is the standard bridge between double-layer structure and heterogeneous kinetics.

## Depends on

None.

## Proof depends on

None.

## Expansion

The rate is $k^{t}(E-\phi_2)\,c_O^{\mathrm{OHP}}$; substituting assumption (ii) gives $k^{t}(E-\phi_2)=k^{t}(E)e^{\alpha nf\phi_2}$, and assumption (i) contributes $e^{-zf\phi_2}$, which multiply to the stated factor. The Gouy–Chapman relation follows from the one-dimensional Poisson–Boltzmann first integral with electroneutrality $\sigma^M+\sigma^d=0$, and inverting the strictly increasing $\sinh$ gives $\phi_2$ as a smooth function of $(\sigma^M,c_e)$. The Tafel-slope formula is the derivative of $\ln k_{app}$ by the chain rule. Prerequisites: the Gouy–Chapman charge–potential relation for a $z_e{:}z_e$ electrolyte and the dilute-reactant assumption that the reactant does not perturb $\phi_2$.

## Sources

- [A. J. Bard and L. R. Faulkner, Electrochemical Methods: Fundamentals and Applications, 2nd ed., Wiley (2001), §13.7 (Effect of double-layer structure on electrode reaction rates); see also A. N. Frumkin, Z. Phys. Chem. 164A (1933), 121–133](https://doi.org/10.1515/zpch-1933-16411)
