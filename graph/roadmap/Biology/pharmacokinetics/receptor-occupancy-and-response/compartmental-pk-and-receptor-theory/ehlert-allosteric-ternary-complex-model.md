# Ehlert allosteric ternary complex model

For an allosteric modulator that multiplies agonist affinity by $\alpha$, the agonist dose ratio is $(1+[B]/K_B)/(1+\alpha[B]/K_B)$; for $0<\alpha<1$ it saturates at $1/\alpha$ and the Schild plot is curvilinear, unlike competitive antagonism.

Let a receptor have an orthosteric site for agonist $A$ and a distinct allosteric site for modulator $B$, with dissociation constant $K_B>0$ for $B$ on the free receptor, and let bound $B$ multiply the agonist affinity by $\alpha>0$, at mass-action equilibrium with response an increasing function of agonist occupancy. Let $r([B])$ be the ratio of agonist concentrations producing equal occupancy with and without $B$.

**Theorem (Ehlert, 1988).** Under the hypotheses above, for all $[B]\ge0$,

$$
r([B])=\frac{1+[B]/K_B}{1+\alpha[B]/K_B} .
$$

If $\alpha=1$ then $r\equiv1$; if $\alpha>1$ then $r<1$ for $[B]>0$ (potentiation). If $0<\alpha<1$ then $1<r<1/\alpha$ for $[B]>0$, $r\to1/\alpha$ as $[B]\to\infty$, and the Schild plot of $\log(r-1)$ against $\log[B]$ is defined for $[B]>0$ but is not the unit-slope line $r-1=[B]/K_B$ of competitive antagonism.

## Depends on

None.

## Proof depends on

- [Two-ligand competitive mass-action binding model](../../../biochemistry/molecular-foundations/ligand-binding-equilibria/two-ligand-competitive-binding-model.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Equilibrium binding of an orthosteric agonist and an allosteric modulator to distinct sites with cooperativity
2. Equal-occupancy null method giving the agonist dose ratio
3. Neutral, inhibitory and enhancing modulators, saturation of the dose ratio and the curvilinear Schild plot for 0 < alpha < 1

## Sources

- [F. J. Ehlert, *Estimation of the affinities of allosteric ligands using radioligand binding and pharmacological null methods*, Mol. Pharmacol. 33 (1988), 187-194](https://doi.org/10.1016/s0026-895x(25)13145-3)
