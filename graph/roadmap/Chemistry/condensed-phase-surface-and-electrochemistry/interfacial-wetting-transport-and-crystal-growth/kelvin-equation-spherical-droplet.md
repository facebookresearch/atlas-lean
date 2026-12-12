# Kelvin Equation for Vapor Pressure over Spherical Droplets

A small spherical droplet of an incompressible liquid has a higher equilibrium vapor pressure than a flat surface, $\ln(p/p_\infty)=2\gamma V_m/(rRT)$ to leading order, while vapor in a bubble has a lower one; at fixed supersaturation the unique equilibrium radius is unstable.

Let $T>0$ be fixed, $R$ the gas constant, $\gamma>0$ the constant liquid–vapor surface tension, and $V_m>0$ the molar volume of the liquid, assumed incompressible. The vapor is an ideal gas with chemical potential $\mu_v(p)=\mu_v(p_\infty)+RT\ln(p/p_\infty)$, where $p_\infty>0$ is the saturation vapor pressure over a flat surface, characterized by $\mu_l(p_\infty)=\mu_v(p_\infty)$ with $\mu_l(P)=\mu_l(p_\infty)+V_m(P-p_\infty)$. A droplet of radius $r>0$ surrounded by vapor at pressure $p>0$ has internal liquid pressure $p+2\gamma/r$ by the Young–Laplace equation. Then the droplet is in equilibrium with the vapor (equal chemical potentials) if and only if

$$
RT\ln\frac{p}{p_\infty}-V_m\,(p-p_\infty)=\frac{2\gamma V_m}{r}.
$$

In the regime $V_m\,|p-p_\infty|\ll RT\,|\ln(p/p_\infty)|$, which holds when the liquid molar volume is negligible against the vapor molar volume $RT/p$, this reduces to the Kelvin equation

$$
\ln\frac{p}{p_\infty}=\frac{2\gamma V_m}{rRT}.
$$

For a vapor bubble of radius $r$ inside the liquid, whose interface is concave toward the liquid, the same argument holds with $r$ replaced by $-r$, so the equilibrium vapor pressure is below $p_\infty$. For a given ambient vapor pressure $p>p_\infty$ the Kelvin equation has exactly one root $r^*=2\gamma V_m/(RT\ln(p/p_\infty))$; a droplet with $r>r^*$ has equilibrium vapor pressure below $p$ and grows by condensation, and one with $r<r^*$ evaporates, so $r^*$ is an unstable equilibrium.

## Context

The Kelvin equation governs homogeneous nucleation of droplets, capillary condensation in porous materials and the size dependence of evaporation, and is the curvature correction behind pore-size analysis from adsorption isotherms.

## Depends on

- [Young–Laplace Equation for Capillary Pressure](young-laplace-capillary-pressure.md)

## Proof depends on

- [Young–Laplace Equation for Capillary Pressure](young-laplace-capillary-pressure.md)

## Expansion

Equilibrium requires $\mu_l(p+2\gamma/r)=\mu_v(p)$. Substituting the incompressible-liquid expansion of $\mu_l$, the ideal-gas expression for $\mu_v$ and the flat-surface condition $\mu_l(p_\infty)=\mu_v(p_\infty)$ gives the exact relation displayed above; dropping the term $V_m(p-p_\infty)$ gives the Kelvin form. For the bubble the Young–Laplace jump changes sign because the liquid is on the convex side. Uniqueness of $r^*$ is immediate since $\ln(p/p_\infty)>0$, and the stability statement follows because $2\gamma V_m/(rRT)$ is strictly decreasing in $r$, so the sign of $\ln p-\ln p_{\mathrm{eq}}(r)$ changes at $r^*$ from negative to positive. Prerequisites are the chemical potential of an incompressible phase and of an ideal gas as functions of pressure, and the Young–Laplace pressure jump for a sphere.

## Sources

- [W. Thomson, On the equilibrium of vapour at a curved surface of liquid, Phil. Mag. 42 (1871) 448–452](https://doi.org/10.1080/14786447108640606)
