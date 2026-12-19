# Calcium carbonate saturation state Omega and shoaling saturation horizon

The saturation state $\Omega=[\mathrm{Ca^{2+}}][\mathrm{CO_3^{2-}}]/K_{\mathrm{sp}}^{\ast}$ compares the ion product with the solubility product of calcite or aragonite; in the reduced model at fixed calcium and carbonate alkalinity and fixed constants it falls as $p\mathrm{CO_2}$ rises, and the horizon shoals if a unit crossing remains, else leaves the interior.

**Definition.** Fix a calcium carbonate mineral, calcite or aragonite, and let $K_{\mathrm{sp}}^{\ast}(T,S,P)>0$ be its stoichiometric solubility product (in $\mathrm{mol^2\,kg^{-2}}$) at temperature $T$, salinity $S$ and pressure $P$. For seawater with $[\mathrm{Ca^{2+}}]>0$ and $[\mathrm{CO_3^{2-}}]\ge0$ the saturation state with respect to that mineral is

$$
\Omega=\frac{[\mathrm{Ca^{2+}}][\mathrm{CO_3^{2-}}]}{K_{\mathrm{sp}}^{\ast}(T,S,P)}\ge0 .
$$

The water is supersaturated if $\Omega>1$, saturated if $\Omega=1$ and undersaturated if $\Omega<1$; dissolution of the mineral is thermodynamically favored exactly when $\Omega<1$.

Consider a water column with depth $z\in[0,H]$, $H>0$, positive downward, with constant $[\mathrm{Ca^{2+}}]=\mathrm{Ca}>0$ (calcium is conservative) and carbonate-ion profile $c(z)>0$, and write $\Omega(z)=\mathrm{Ca}\,c(z)/K_{\mathrm{sp}}^{\ast}(z)$. Assume that $c$ is continuous and nonincreasing and that $K_{\mathrm{sp}}^{\ast}$ is continuous and strictly increasing in $z$ (the pressure effect), so $\Omega$ is continuous and strictly decreasing. If $\Omega(0)>1>\Omega(H)$, the saturation horizon is the unique $z_s\in(0,H)$ with $\Omega(z_s)=1$.

Under these hypotheses:

1. in the reduced carbonate-alkalinity model at fixed carbonate alkalinity, temperature, salinity and pressure, $\Omega$ is a strictly decreasing function of $p\mathrm{CO_2}$, because $[\mathrm{CO_3^{2-}}]$ is;
2. (shoaling) let a perturbed column keep the same calcium concentration and the same solubility-product profile $K_{\mathrm{sp}}^{\ast}(z)$, with a continuous nonincreasing carbonate profile satisfying $0<\tilde c(z)<c(z)$ for every $z$, as after uniform $\mathrm{CO_2}$ invasion; if $\tilde\Omega(0)>1$, its saturation horizon $\tilde z_s$ exists and $\tilde z_s<z_s$, and if $\tilde\Omega(0)\le1$, the column is undersaturated on all of $(0,H]$.

## Depends on

- [Ocean acidification: monotonic H+ increase and carbonate-ion depletion under rising pCO2](ocean-acidification-ph-and-carbonate-ion-depletion.md)

## Proof depends on

- [Ocean acidification: monotonic H+ increase and carbonate-ion depletion under rising pCO2](ocean-acidification-ph-and-carbonate-ion-depletion.md)

## Expansion

Item 1 is the carbonate-ion depletion result at fixed calcium and fixed solubility product. For item 2, $\tilde\Omega(z)=\mathrm{Ca}\,\tilde c(z)/K_{\mathrm{sp}}^{\ast}(z)<\Omega(z)$ for every $z$, and $\tilde\Omega$ is strictly decreasing because $\tilde c>0$ is nonincreasing and $K_{\mathrm{sp}}^{\ast}$ strictly increasing. Hence $\tilde\Omega(z_s)<\Omega(z_s)=1$ and $\tilde\Omega<1$ on $[z_s,H]$. If $\tilde\Omega(0)>1$, the intermediate value theorem gives a root in $(0,z_s)$, unique by strict monotonicity; if $\tilde\Omega(0)\le1$, strict monotonicity gives $\tilde\Omega<1$ on $(0,H]$.

## Sources

- J. C. Orr, V. J. Fabry, O. Aumont, et al., Anthropogenic ocean acidification over the twenty-first century and its impact on calcifying organisms, Nature 437 (2005), 681–686, [DOI:10.1038/nature04095](https://doi.org/10.1038/nature04095)
- J. L. Sarmiento and N. Gruber, Ocean Biogeochemical Dynamics, Princeton University Press (2006), Section 9.3
- R. E. Zeebe and D. Wolf-Gladrow, CO2 in Seawater: Equilibrium, Kinetics, Isotopes, Elsevier (2001), Section 1.1.7, [DOI:10.1016/S0422-9894(01)80002-7](https://doi.org/10.1016/S0422-9894%2801%2980002-7)
