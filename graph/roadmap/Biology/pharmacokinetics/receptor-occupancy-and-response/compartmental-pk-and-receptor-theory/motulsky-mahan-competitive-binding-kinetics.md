# Motulsky-Mahan kinetics of competitive radioligand binding

When a radioligand and an unlabelled competitor are added together, mass-action kinetics give specific binding as an explicit double exponential, from which the competitor's association and dissociation rate constants can be estimated.

Let labelled ligand $L$ and unlabelled competitor $I$ at constant concentrations $[L],[I]>0$ bind a single class of $B_{\max}$ receptors with association and dissociation rate constants $k_1,k_2>0$ (for $L$) and $k_3,k_4>0$ (for $I$), receptors being free at $t=0$. Put $K_A=k_1[L]+k_2$, $K_B=k_3[I]+k_4$, $S=\sqrt{(K_A-K_B)^2+4k_1k_3[L][I]}$, $K_F=(K_A+K_B+S)/2$ and $K_S=(K_A+K_B-S)/2$.

**Theorem (Motulsky and Mahan, 1984).** Under the hypotheses above $0<K_S<K_F$ and the specific binding of $L$ is

$$
B(t)=\frac{B_{\max}k_1[L]}{K_F-K_S}\Bigl(\frac{k_4(K_F-K_S)}{K_FK_S}+\frac{k_4-K_F}{K_F}e^{-K_Ft}-\frac{k_4-K_S}{K_S}e^{-K_St}\Bigr),
$$

which tends to the competitive equilibrium value as $t\to\infty$.

## Depends on

- [Two-ligand competitive mass-action binding model](../../../biochemistry/molecular-foundations/ligand-binding-equilibria/two-ligand-competitive-binding-model.md)

## Proof depends on

- [Two-ligand competitive mass-action binding model](../../../biochemistry/molecular-foundations/ligand-binding-equilibria/two-ligand-competitive-binding-model.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Linear kinetic equations for receptor occupancy by a labelled and an unlabelled ligand under pseudo-first-order conditions
2. Eigenvalues of the two-dimensional system and the explicit double-exponential solution
3. Identifiability of the competitor's association and dissociation rate constants from the time course

## Sources

- [H. J. Motulsky and L. C. Mahan, *The kinetics of competitive radioligand binding predicted by the law of mass action*, Mol. Pharmacol. 25 (1984), 1-9](https://doi.org/10.1016/s0026-895x(25)15016-5)
