# Ostwald–Freundlich Size-Dependent Solubility Law

The solubility of a spherical crystal rises as its radius falls, $\ln(c_r/c_\infty)=2\gamma V_m/(rRT)$, so at each supersaturation there is exactly one equilibrium radius, the critical size, and it is unstable: larger crystals grow and smaller ones dissolve.

Let $T>0$, $R$ the gas constant, $\gamma>0$ the isotropic crystal–solution interfacial energy and $V_m>0$ the molar volume of the solid, assumed incompressible. The solute forms an ideal dilute solution held at fixed pressure $P$, with chemical potential $\mu_{\mathrm{sol}}(c)=\mu^\circ+RT\ln c$ at molar concentration $c>0$, and the solute is a single undissociated species. Let $c_\infty>0$ be the solubility of a flat (macroscopic) crystal, defined by $\mu_s(P)=\mu^\circ+RT\ln c_\infty$, where $\mu_s$ is the molar chemical potential of the solid. A spherical crystal of radius $r>0$ is at internal pressure $P+2\gamma/r$ by the Young–Laplace equation, so $\mu_s(P+2\gamma/r)=\mu_s(P)+2\gamma V_m/r$. Then the crystal is in equilibrium with solution of concentration $c_r$ if and only if

$$
\ln\frac{c_r}{c_\infty}=\frac{2\gamma V_m}{rRT}.
$$

Hence $r\mapsto c_r$ is strictly decreasing with $c_r\to c_\infty$ as $r\to\infty$. For a common solution of concentration $c$ with supersaturation ratio $S=c/c_\infty$, an equilibrium radius exists if and only if $S>1$, and then it is unique:

$$
r^*=\frac{2\gamma V_m}{RT\ln S}.
$$

A crystal with $r>r^*$ has $c_r<c$ and gains solute, while one with $r<r^*$ has $c_r>c$ and loses solute, so $r^*$ is an unstable equilibrium.

## Context

The Ostwald–Freundlich law is the thermodynamic driving force of Ostwald ripening and sets the critical nucleus size in classical nucleation theory for precipitation and crystallization from solution. It is the solid–solution analogue of the Kelvin equation.

## Depends on

- [Young–Laplace Equation for Capillary Pressure](young-laplace-capillary-pressure.md)

## Proof depends on

- [Young–Laplace Equation for Capillary Pressure](young-laplace-capillary-pressure.md)

## Expansion

Equilibrium is equality of the solute chemical potential in the solution and in the pressurized solid, $\mu^\circ+RT\ln c_r=\mu_s(P)+2\gamma V_m/r$; subtracting the flat-crystal condition gives the law exactly within the stated model, with no further approximation because the solution pressure is held fixed. Strict monotonicity in $r$ is immediate, and the critical radius is the unique solution of $\ln S=2\gamma V_m/(rRT)$, which requires $\ln S>0$. The direction of solute transfer is the sign of $\mu_{\mathrm{sol}}(c)-\mu_s(P+2\gamma/r)=RT(\ln c-\ln c_r)$, which changes from negative to positive as $r$ crosses $r^*$. Prerequisites are the chemical potential of an incompressible solid as a function of pressure, the ideal dilute solution model, and the Young–Laplace jump for a sphere; for a dissociating solute the left side acquires the stoichiometric factor $\nu$, which is excluded here.

## Sources

- [J. W. Mullin, Crystallization, 4th ed., Butterworth-Heinemann (2001), §3.3 (Ostwald–Freundlich equation)](https://doi.org/10.1016/B978-075064833-2/50005-X)
