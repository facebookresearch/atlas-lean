# Haldane relation of the convenience rate law

At positive enzyme and reactant concentrations, the convenience rate law vanishes exactly when the mass-action ratio of products to substrates equals the ratio of turnover rates times the ratio of the products' and substrates' constants, each raised to its stoichiometric coefficient.

**Setting.** Use the reaction, parameters and normalized concentrations of the [convenience rate law](convenience-rate-law.md), and assume $E>0$ and all $a_i>0$ and $b_j>0$.

**Statement.** $v(a,b)=0$ if and only if

$$
\frac{\prod_j b_j^{\,\beta_j}}{\prod_i a_i^{\,\alpha_i}}=\frac{k^{\mathrm{cat}}_+}{k^{\mathrm{cat}}_-}\,\frac{\prod_j\bigl(k^{\mathrm M}_{b_j}\bigr)^{\beta_j}}{\prod_i\bigl(k^{\mathrm M}_{a_i}\bigr)^{\alpha_i}}.
$$

Consequently, if the reaction has an equilibrium state with positive concentrations, its equilibrium constant $k^{\mathrm{eq}}=\prod_jb_j^{\beta_j}/\prod_ia_i^{\alpha_i}$, evaluated there, equals the right-hand side, so the turnover rates and the constants of one reaction cannot be chosen independently of its equilibrium constant. The statement concerns the rate law without modifiers; multiplying by modifier prefactors that are nonzero at the given modifier concentrations does not change where the rate vanishes.

## Depends on

- [Convenience rate law](convenience-rate-law.md)

## Proof depends on

- [Convenience rate law](convenience-rate-law.md)

## Expansion

The denominator of the rate law is at least $1$ and $E>0$, so $v=0$ exactly when the numerator vanishes: $k^{\mathrm{cat}}_+\prod_i\tilde a_i^{\,\alpha_i}=k^{\mathrm{cat}}_-\prod_j\tilde b_j^{\,\beta_j}$. Substituting $\tilde a_i=a_i/k^{\mathrm M}_{a_i}$ and $\tilde b_j=b_j/k^{\mathrm M}_{b_j}$ and dividing by $k^{\mathrm{cat}}_-\prod_ia_i^{\alpha_i}\prod_j(k^{\mathrm M}_{b_j})^{-\beta_j}$, all positive, gives the displayed equation.

The source obtains this relation by setting its Eq. (3) to zero and calls it the Haldane relationship for the convenience kinetics. For a network it writes the logarithmic form $\ln k^{\mathrm{eq}}_l=\ln k^{\mathrm{cat}}_{+l}-\ln k^{\mathrm{cat}}_{-l}+\sum_i n_{il}\ln k^{\mathrm M}_{li}$ with signed stoichiometric coefficients $n_{il}$, and it couples the equilibrium constants of all reactions through formation energies, which motivates its thermodynamically independent parameterization; those network statements are outside this page.

For the one-substrate, one-product mechanism, the [Haldane relation at equilibria with nonzero free enzyme](../../../../systems-biology/enzyme-kinetics/reversible-michaelis-menten-kinetics/haldane-of-rev-field-eq-zero.md) gives the corresponding relation in elementary reaction-rate constants. The present formula instead uses turnover and substrate constants and allows general stoichiometric coefficients.

## Sources

- W. Liebermeister and E. Klipp, *Bringing metabolic networks to life: convenience rate law and thermodynamic constraints*, Theoretical Biology and Medical Modelling 3 (2006) 41, <https://doi.org/10.1186/1742-4682-3-41>, read in the published open-access version (PubMed Central PMC1781438): Results, "Thermodynamic dependence between parameters", Eq. (15) (equilibrium constant), Eq. (16) (Haldane relationship from setting Eq. (3) to zero) and Eq. (17) (logarithmic form).
