# Burke–Schumann Infinite-Rate Diffusion-Flame Theorem

With equal reactant diffusivities, a one-step diffusion flame is described by a reaction-free mixture fraction, and in the infinite-rate limit the flame is a sheet on the stoichiometric surface with species and temperature piecewise linear in the mixture fraction.

Let a steady or unsteady flow with density $\rho>0$ and velocity $\mathbf{v}$ satisfy mass conservation $\rho_t + \nabla\cdot(\rho\mathbf{v}) = 0$ in a domain $\mathcal{D}$, and define $\mathcal{L}\psi = \rho\psi_t + \rho\mathbf{v}\cdot\nabla\psi - \nabla\cdot(\rho\mathcal{D}_m\nabla\psi)$ with one diffusivity $\mathcal{D}_m>0$ common to fuel, oxidizer and heat (equal diffusivities and unit Lewis number). The one-step reaction $F + \nu O \to (1+\nu)P$, with $\nu>0$ the mass of oxidizer consumed per unit mass of fuel, has fuel consumption rate $w \ge 0$:

$$
\mathcal{L}Y_F = -w, \qquad \mathcal{L}Y_O = -\nu w, \qquad \mathcal{L}(c_pT) = q\,w,
$$

with $c_p>0$ constant and $q>0$ the heat released per unit mass of fuel. The boundary $\partial\mathcal{D}$ consists of a fuel inlet where $(Y_F,Y_O,T) = (Y_{F,0},0,T_F)$, an oxidizer inlet where $(Y_F,Y_O,T)=(0,Y_{O,\infty},T_O)$, and walls or outlets where all three fields have zero normal flux, with $Y_{F,0}, Y_{O,\infty}>0$. Assume the linear problem $\mathcal{L}\psi=0$ with these boundary types has a unique solution for given inlet values.

(i) Mixture fraction. Define

$$
Z = \frac{\nu Y_F - Y_O + Y_{O,\infty}}{\nu Y_{F,0} + Y_{O,\infty}} .
$$

Then $\mathcal{L}Z=0$, $Z=1$ on the fuel inlet and $Z=0$ on the oxidizer inlet, independently of $w$. Likewise $c_pT + qY_F = c_pT_O + (c_pT_F + qY_{F,0} - c_pT_O)\,Z$.

(ii) Infinite-rate (Burke–Schumann) limit. Suppose in addition $Y_F \ge 0$, $Y_O \ge 0$ and $Y_FY_O = 0$ throughout $\mathcal{D}$. Let $Z_{st} = 1/(1 + \nu Y_{F,0}/Y_{O,\infty})$. Then the reaction is confined to the surface $\{Z = Z_{st}\}$, and

$$
Y_F = Y_{F,0}\,\frac{\max(Z - Z_{st},0)}{1-Z_{st}}, \qquad Y_O = Y_{O,\infty}\,\frac{\max(Z_{st}-Z,0)}{Z_{st}},
$$

$$
T = T_O + (T_F - T_O)Z + \frac{qY_{F,0}}{c_p}\,\min\!\left( Z,\ \frac{Z_{st}(1-Z)}{1-Z_{st}} \right).
$$

In particular the flame temperature on the sheet is $T_O + (T_F-T_O)Z_{st} + qY_{F,0}Z_{st}/c_p$, the maximum over $Z \in [0,1]$ of the piecewise-linear profile when $T_F$ and $T_O$ are not too different.

## Context

The Burke–Schumann construction reduces a reacting flow to a passive scalar problem and is the basis of flame-sheet and flamelet models of nonpremixed combustion, such as candle and jet diffusion flames. It shows that, in the fast-chemistry limit, flame position and temperature are set by mixing alone.

## Depends on

None.

## Proof depends on

None.

## Expansion

Part (i) is linear algebra on the conservation laws: $\mathcal{L}(\nu Y_F - Y_O) = -\nu w + \nu w = 0$ and $\mathcal{L}(c_pT + qY_F) = 0$, while the boundary values of both coupling functions are affine images of those of $Z$, so uniqueness of the linear boundary-value problem identifies them. For (ii), $\nu Y_F - Y_O = (\nu Y_{F,0}+Y_{O,\infty})(Z - Z_{st})$ by the definition of $Z_{st}$, and nonnegativity with $Y_FY_O=0$ forces $\nu Y_F$ and $Y_O$ to be the positive and negative parts of this quantity; substituting into the enthalpy coupling function gives $T$. The reaction rate is then a nonnegative measure supported on $\{Z=Z_{st}\}$, equal to the jump of the normal fluxes there. Prerequisites are a uniqueness theorem for the linear convection-diffusion problem with mixed inlet and no-flux boundary data, and, to connect with finite-rate chemistry, a compactness theorem showing that solutions with rate $\mathrm{Da}\,Y_FY_O\,k(T)$ converge as $\mathrm{Da}\to\infty$ to a limit satisfying $Y_FY_O=0$.

## Sources

- [S. P. Burke and T. E. W. Schumann, Diffusion flames, Ind. Eng. Chem. 20 (1928) 998–1004](https://doi.org/10.1021/ie50226a005)
