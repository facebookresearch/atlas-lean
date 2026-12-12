# Two-ligand competitive mass-action binding model

When two ligands compete mutually exclusively for the same single class of identical, independent receptor sites, equilibrium is governed by two coupled mass-action relations and a three-species receptor conservation law.

**Definition.** Work in the ideal mass-action framework of the [one-step mass-action ligand-binding model](one-step-mass-action-binding-model.md) with total receptor site concentration $R_T > 0$. Let a tracer ligand $L$ and a competing ligand $A$ bind to $R$ with positive dissociation constants $K_L > 0$ and $K_A > 0$, forming binary complexes $RL$ and $RA$ with no ternary complex $ARL$ (the $\alpha = 0$ mutually exclusive limit of the ternary complex mechanism). Nonnegative free concentrations $[R], [L], [A] \ge 0$ and complex concentrations $[RL], [RA] \ge 0$ form a **competitive binding equilibrium** when they satisfy

$$
K_L\,[RL] = [R]\,[L], \qquad K_A\,[RA] = [R]\,[A], \qquad [R] + [RL] + [RA] = R_T.
$$

For a fixed free competitor concentration $[A] \ge 0$, define the **apparent dissociation constant** of $L$ by

$$
K_{L, \mathrm{app}}([A]) = K_L\left(1 + \frac{[A]}{K_A}\right).
$$

For a fixed positive free tracer concentration $[L] > 0$, write $B([A]) = [RL]$ for the equilibrium tracer-complex concentration as a function of free $[A] \ge 0$; a **half-inhibitory free competitor concentration** $\mathrm{IC}_{50} > 0$ is a solution of $B(\mathrm{IC}_{50}) = \frac{1}{2} B(0)$.

## Depends on

- [One-step mass-action ligand-binding model](one-step-mass-action-binding-model.md)

## Proof depends on

None.

## Related topics

- [Competitive binding shift and the Cheng–Prusoff relation](competitive-binding-and-the-cheng-prusoff-relation.md) establishes the occupancy shift, uniqueness of $\mathrm{IC}_{50} = K_A(1 + [L]/K_L)$, and the affinity-ratio plot.

## Sources

- E. C. Hulme and M. A. Trevethick, "Ligand binding assays at equilibrium: validation and interpretation", *British Journal of Pharmacology* 161(6) (2010), 1219–1237, <https://doi.org/10.1111/j.1476-5381.2009.00604.x> (PMC3000649): Introduction ($K_i = \mathrm{IC}_{50}/(1 + [L]/K_{dL})$) and section "Binding properties of unlabelled ligands derived from modulation of the receptor-specific binding of the radiolabelled ligand" (Figure 4, $\alpha = 0$ mutually exclusive competitive binding, and Eq. (6)).
- O. Arunlakshana and H. O. Schild, "Some quantitative uses of drug antagonists", *British Journal of Pharmacology and Chemotherapy* 14(1) (1959), 48–58, <https://doi.org/10.1111/j.1476-5381.1959.tb00928.x> (PMC1481829, abstract: competitive mass-law binding hypothesis).
