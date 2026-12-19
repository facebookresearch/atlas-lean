# Bjerrum carbonate speciation fractions and bicarbonate maximum

For a closed carbonate system with dissociation constants $K_1,K_2>0$, the Bjerrum fractions of $\mathrm{CO_2^{\ast}}$ and $\mathrm{CO_3^{2-}}$ are strictly monotone in $h=[\mathrm{H^+}]>0$, the bicarbonate fraction peaks exactly at $h=\sqrt{K_1K_2}$, and adjacent fractions cross exactly at $h=K_1$ and $h=K_2$.

Fix temperature, salinity and pressure, so that the stoichiometric dissociation constants $K_1=h[\mathrm{HCO_3^-}]/[\mathrm{CO_2^{\ast}}]$ and $K_2=h[\mathrm{CO_3^{2-}}]/[\mathrm{HCO_3^-}]$ are fixed positive numbers; concentrations are in $\mathrm{mol\,kg^{-1}}$ of seawater and $h>0$ is the hydrogen-ion concentration on the same scale. By the species-sum result, for dissolved inorganic carbon $C=[\mathrm{CO_2^{\ast}}]+[\mathrm{HCO_3^-}]+[\mathrm{CO_3^{2-}}]>0$ the three concentrations are $\alpha_0(h)C$, $\alpha_1(h)C$ and $\alpha_2(h)C$, where

$$
D(h)=h^2+K_1h+K_1K_2>0,\qquad \alpha_0(h)=\frac{h^2}{D(h)},\quad \alpha_1(h)=\frac{K_1h}{D(h)},\quad \alpha_2(h)=\frac{K_1K_2}{D(h)},
$$

so that $0<\alpha_i<1$ and $\alpha_0+\alpha_1+\alpha_2=1$. These Bjerrum fractions are the setup; the new content is their shape.

**Theorem.** Let $h_\ast=\sqrt{K_1K_2}$.

1. (monotonicity and limits) $\alpha_0$ is strictly increasing and $\alpha_2$ strictly decreasing on $(0,\infty)$, with $\alpha_0\to0$ and $\alpha_2\to1$ as $h\to0^+$, and $\alpha_0\to1$ and $\alpha_2\to0$ as $h\to\infty$.
2. (bicarbonate maximum) $\alpha_1$ is strictly increasing on $(0,h_\ast]$ and strictly decreasing on $[h_\ast,\infty)$, its maximum value is $\alpha_1(h_\ast)=1/(1+2\sqrt{K_2/K_1})$, and $\alpha_0(h_\ast)=\alpha_2(h_\ast)$.
3. (crossovers) $\alpha_0(h)=\alpha_1(h)$ if and only if $h=K_1$, and $\alpha_1(h)=\alpha_2(h)$ if and only if $h=K_2$; more precisely $\alpha_0>\alpha_1$ exactly for $h>K_1$ and $\alpha_1>\alpha_2$ exactly for $h>K_2$.

These statements need only $K_1,K_2>0$. If moreover $K_1>K_2$, as in seawater, bicarbonate exceeds both other species exactly on the nonempty interval $K_2<h<K_1$. In terms of $\mathrm{pH}=-\log_{10}h$, with $h$ in the units of the constants, the bicarbonate maximum sits at $\mathrm{pH}_\ast=\tfrac12(\mathrm{p}K_1+\mathrm{p}K_2)$, where $\mathrm{p}K_i=-\log_{10}K_i$.

## Depends on

- [The three carbonate species sum to the total dissolved carbon](../../../../Chemistry/solutions-and-aqueous-equilibria/carbonate-speciation-and-alkalinity/carbonate-species-sum.md)

## Proof depends on

- [The three carbonate species sum to the total dissolved carbon](../../../../Chemistry/solutions-and-aqueous-equilibria/carbonate-speciation-and-alkalinity/carbonate-species-sum.md)

## Expansion

The species formulas come from the mass-action laws and the species sum. Item 1 follows from $\alpha_0=(1+K_1/h+K_1K_2/h^2)^{-1}$ and $\alpha_2=(1+h/K_2+h^2/(K_1K_2))^{-1}$. For item 2 write $\alpha_1=K_1/(K_1+h+K_1K_2/h)$: the map $h\mapsto h+K_1K_2/h$ is strictly decreasing on $(0,h_\ast]$, strictly increasing on $[h_\ast,\infty)$, and by the AM–GM inequality its minimum is $2h_\ast$. Item 3 uses $\alpha_0/\alpha_1=h/K_1$ and $\alpha_1/\alpha_2=h/K_2$.

## Sources

- R. E. Zeebe and D. Wolf-Gladrow, CO2 in Seawater: Equilibrium, Kinetics, Isotopes, Elsevier (2001), Section 1.1, [DOI:10.1016/S0422-9894(01)80002-7](https://doi.org/10.1016/S0422-9894%2801%2980002-7)
- J. L. Sarmiento and N. Gruber, Ocean Biogeochemical Dynamics, Princeton University Press (2006), Section 8.2
