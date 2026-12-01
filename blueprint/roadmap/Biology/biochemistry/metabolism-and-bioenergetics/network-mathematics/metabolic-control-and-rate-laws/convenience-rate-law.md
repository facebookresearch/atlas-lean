# Convenience rate law

The convenience rate law gives the rate of a reversible enzymatic reaction with any number of substrates and products, any stoichiometric coefficients, and optional activators and inhibitors, by one saturable formula whose denominator holds one term per enzyme–reactant complex.

**Setting.** Consider a reaction $\alpha_1A_1+\alpha_2A_2+\cdots\rightleftharpoons\beta_1B_1+\beta_2B_2+\cdots$ with positive integer stoichiometric coefficients $\alpha_i$ and $\beta_j$. Let $a_i\ge0$ and $b_j\ge0$ be the substrate and product concentrations, $E\ge0$ the enzyme concentration, $k^{\mathrm{cat}}_+>0$ and $k^{\mathrm{cat}}_->0$ the forward and backward turnover rates, and $k^{\mathrm M}_{a_i}>0$ and $k^{\mathrm M}_{b_j}>0$ the substrate and product constants. Write the normalized concentrations

$$
\tilde a_i=\frac{a_i}{k^{\mathrm M}_{a_i}},\qquad \tilde b_j=\frac{b_j}{k^{\mathrm M}_{b_j}}.
$$

**Definition.** The convenience rate law is

$$
v(a,b)=E\,\frac{k^{\mathrm{cat}}_+\prod_i\tilde a_i^{\,\alpha_i}-k^{\mathrm{cat}}_-\prod_j\tilde b_j^{\,\beta_j}}{\prod_i\Bigl(\sum_{m=0}^{\alpha_i}\tilde a_i^{\,m}\Bigr)+\prod_j\Bigl(\sum_{m=0}^{\beta_j}\tilde b_j^{\,m}\Bigr)-1}.
$$

**Modifiers.** For each activator with concentration $d\ge0$ and activation constant $k^{\mathrm A}>0$ the rate is multiplied by $h_{\mathrm A}(d,k^{\mathrm A})=d/(k^{\mathrm A}+d)$, or, in the alternative form, by $1+d/k^{\mathrm A}$; for each inhibitor with concentration $d\ge0$ and inhibition constant $k^{\mathrm I}>0$ it is multiplied by $h_{\mathrm I}(d,k^{\mathrm I})=k^{\mathrm I}/(k^{\mathrm I}+d)$.

With one substrate and one product, both with coefficient $1$, the definition is the reversible Michaelis–Menten rate law in the form $E\,(k^{\mathrm{cat}}_+\tilde a-k^{\mathrm{cat}}_-\tilde b)/(1+\tilde a+\tilde b)$.

## Depends on

None.

## Proof depends on

None.

## Expansion

*Well-definedness.* Each factor $\sum_{m=0}^{\alpha_i}\tilde a_i^{\,m}$ is at least $1$ for $\tilde a_i\ge0$, so each product in the denominator is at least $1$ and the denominator is at least $1$.

*Origin of the terms.* Multiplied out, the denominator contains every product of normalized substrate powers and every product of normalized product powers, with no mixed substrate–product term; the constant $1$ appears in both products and is subtracted once. The source derives the formula, for the bimolecular reaction $A+X\rightleftharpoons B+Y$ and by the same argument for other stoichiometries, from a random-order mechanism under three assumptions: substrates bind and products dissociate in any order; binding steps are reversible and much faster than the conversion step; and the binding energy of a reactant does not depend on which other reactants are bound. Under these assumptions the constants $k^{\mathrm M}$ are dissociation constants and each denominator term is the equilibrium amount of one enzyme complex relative to the free enzyme. The derivation is the source's motivation; the definition above does not assume a mechanism.

*Special case.* With $\alpha_1=\beta_1=1$ and one reactant on each side the denominator is $(1+\tilde a)+(1+\tilde b)-1=1+\tilde a+\tilde b$. The [reversible Michaelis–Menten rate law](../../../../systems-biology/enzyme-kinetics/reversible-michaelis-menten-kinetics/rev-mmrate.md) is written there in elementary rate constants.

## Sources

- W. Liebermeister and E. Klipp, *Bringing metabolic networks to life: convenience rate law and thermodynamic constraints*, Theoretical Biology and Medical Modelling 3 (2006) 41, <https://doi.org/10.1186/1742-4682-3-41>, read in the published open-access version (PubMed Central PMC1781438): Background, Eq. (1) (reversible Michaelis–Menten form); Results, "The convenience kinetics", Eqs. (2)–(3) (definition for unit and general stoichiometries), Eqs. (4)–(5) (activator and inhibitor prefactors); "Convenience kinetics represents a random-order enzyme mechanism", assumptions (i)–(iii) and Eqs. (7)–(8).
