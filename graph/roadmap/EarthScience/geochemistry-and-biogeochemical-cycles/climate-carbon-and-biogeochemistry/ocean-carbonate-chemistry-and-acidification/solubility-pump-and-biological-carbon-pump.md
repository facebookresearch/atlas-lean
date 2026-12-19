# Ocean solubility pump and biological carbon pump DIC gradient

In a steady box ocean in which deep water forms from cold polar surface water, the deep-minus-warm-surface DIC difference splits exactly into a solubility term, the difference of saturation DIC between the two surface temperatures, plus a soft-tissue term equal to organic-carbon export divided by the overturning flux.

Consider an atmosphere with fixed $\mathrm{CO_2}$ partial pressure $p_a>0$ over two surface boxes, a warm low-latitude box at temperature $T_w$ and a cold polar box at $T_c<T_w$, and one deep box, all with the same salinity and alkalinity $A$. Each surface box is held at gas-exchange equilibrium with the atmosphere, so its DIC equals the saturation value $C_{\mathrm{sat}}(T)$ at its temperature, $p_a$ and $A$. An overturning volume flux $v>0$ (in $\mathrm{m^3\,s^{-1}}$) carries polar surface water into the deep box, deep water up into the warm box, and warm water back to the polar box. Organic carbon is exported from the warm box at rate $P_{\mathrm{exp}}\ge0$ (mol C per second) and fully remineralized to DIC in the deep box; the deep box has no other carbon source or sink, and carbonate formation and the alkalinity change from remineralization are neglected. Concentrations are in $\mathrm{mol\,m^{-3}}$.

**Theorem.** (1) In any steady state of the deep box,

$$
C_{\mathrm{deep}}-C_{\mathrm{sat}}(T_w)=\Delta C_{\mathrm{sol}}+\Delta C_{\mathrm{bio}},\qquad \Delta C_{\mathrm{sol}}=C_{\mathrm{sat}}(T_c)-C_{\mathrm{sat}}(T_w),\qquad \Delta C_{\mathrm{bio}}=\frac{P_{\mathrm{exp}}}{v},
$$

and $\Delta C_{\mathrm{bio}}\ge0$, with equality if and only if $P_{\mathrm{exp}}=0$. (2) Suppose in addition that phosphorus is exported at rate $E_{\mathrm{P}}\ge0$ with $P_{\mathrm{exp}}=r_{\mathrm{C:P}}E_{\mathrm{P}}$ for a fixed Redfield ratio $r_{\mathrm{C:P}}>0$, that all exported phosphorus is remineralized as dissolved deep phosphate, and that the deep box has no other phosphate source or sink. Then at steady state the regenerated phosphate, deep phosphate minus preformed polar phosphate, is $\Delta\mathrm{PO_4}=E_{\mathrm{P}}/v$, and $\Delta C_{\mathrm{bio}}=r_{\mathrm{C:P}}\,\Delta\mathrm{PO_4}$. (3) In the carbonate-alkalinity model with $K_1$, $K_2$ independent of temperature and a strictly decreasing solubility $K_0(T)$, $C_{\mathrm{sat}}$ is strictly decreasing in temperature, so $\Delta C_{\mathrm{sol}}>0$.

## Depends on

- [Only external sources change the total stock](../../box-models-with-internal-transfers/has-deriv-at-total-stock.md)
- [The closed nutrient–biomass total has zero derivative](../../closed-nutrient-biomass-model/nutrient-biomass-conservation.md)

## Proof depends on

- [Only external sources change the total stock](../../box-models-with-internal-transfers/has-deriv-at-total-stock.md)

## Expansion

The deep box receives $vC_{\mathrm{sat}}(T_c)$ by polar sinking and $P_{\mathrm{exp}}$ by remineralization and loses $vC_{\mathrm{deep}}$ by upwelling; its inventory changes only through these external fluxes, so steady state gives $vC_{\mathrm{deep}}=vC_{\mathrm{sat}}(T_c)+P_{\mathrm{exp}}$; subtract $C_{\mathrm{sat}}(T_w)$. Under the hypotheses of item 2 phosphate obeys the same balance, $v\,\mathrm{PO_4^{deep}}=v\,\mathrm{PO_4^{pre}}+E_{\mathrm{P}}$. For item 3 put $c_0=K_0p_a$ and $q=(K_1/K_2)c_0$. The saturated state has $[\mathrm{CO_3^{2-}}]=x$ with $(A-2x)^2=qx$ and $0<x<A/2$; the function $(A-2x)^2-qx$ is strictly decreasing in $x$ on $[0,A/2]$ and strictly decreasing in $q$ for $x>0$, so $x$ is strictly decreasing in $q$, hence in $c_0$. Then $C_{\mathrm{sat}}=c_0+[\mathrm{HCO_3^-}]+x=c_0+A-x$ is strictly increasing in $c_0$, and $K_0(T_c)>K_0(T_w)$ gives $C_{\mathrm{sat}}(T_c)>C_{\mathrm{sat}}(T_w)$.

## Sources

- T. Volk and M. I. Hoffert, Ocean carbon pumps: Analysis of relative strengths and efficiencies in ocean-driven atmospheric CO2 changes, Geophys. Monogr. Ser. 32 (1985), 99–110, [DOI:10.1029/GM032p0099](https://doi.org/10.1029/GM032p0099)
- J. L. Sarmiento and N. Gruber, Ocean Biogeochemical Dynamics, Princeton University Press (2006), Section 8.4
