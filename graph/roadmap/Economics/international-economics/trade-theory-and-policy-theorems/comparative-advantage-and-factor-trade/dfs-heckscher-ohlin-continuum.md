# Heckscher-Ohlin specialization with a continuum of goods

With a continuum of goods ranked by capital intensity and identical technologies in two countries, if trade does not equalize factor prices then the capital-abundant country produces exactly the goods more capital-intensive than a single cutoff.

**Setting.** Two countries, Home and Foreign, have capital and labor endowments $(K,L)$ and $(K^*,L^*)$, all positive, with Home capital-abundant: $K/L>K^*/L^*$. Goods $z\in[0,1]$ have identical constant-returns Cobb-Douglas technologies in both countries, with unit cost

$$
c_z(w,r)=\kappa(z)\,w^{1-\alpha(z)}\,r^{\alpha(z)},
$$

where $\kappa(z)>0$ and the capital share $\alpha:[0,1]\to(0,1)$ is continuous and strictly increasing, so goods are ranked by capital intensity with no intensity reversals. Preferences are identical Cobb-Douglas with positive continuous expenditure density, trade is free and costless, and the economies are [factor-endowment economies](competitive-factor-endowment-economy.md).

**Theorem (Dornbusch, Fischer & Samuelson 1980).** In any free-trade equilibrium with factor prices $(w,r)$ at Home and $(w^*,r^*)$ in Foreign that are not proportional (no factor price equalization), one has $w/r>w^*/r^*$, and there is a cutoff $\tilde z\in(0,1)$ such that Home produces exactly the goods $z>\tilde z$ and Foreign exactly the goods $z<\tilde z$, apart from the cutoff good.

**Remark.** Since $\ln c_z(w,r)-\ln c_z(w^*,r^*)=\ln(w/w^*)+\alpha(z)\ln\big((r/r^*)/(w/w^*)\big)$ is strictly monotone in $z$ when factor prices are not proportional, each country's set of cheapest goods is an interval.

## Expansion

- Show that the log cost ratio between countries is affine in alpha(z), hence strictly monotone in z when factor prices are not proportional, so specialization sets are complementary intervals.
- Use full employment with Cobb-Douglas demand to show that the country producing the high-alpha interval must have the higher wage-rental ratio.
- Combine the relative endowment ranking with factor-market clearing to rule out the orientation in which Home produces the labor-intensive interval.
- Verify the cutoff lies in the open interval by showing each country must produce a set of goods of positive measure.

## Depends on

- [Competitive constant-returns economy with factor endowments](competitive-factor-endowment-economy.md)

## Proof depends on

None.

## Sources

- [Dornbusch, Fischer & Samuelson (1980), Heckscher-Ohlin trade theory with a continuum of goods, Quarterly Journal of Economics](https://doi.org/10.2307/1885496)
