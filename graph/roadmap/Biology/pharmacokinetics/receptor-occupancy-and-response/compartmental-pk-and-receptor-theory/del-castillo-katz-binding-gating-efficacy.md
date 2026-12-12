# del Castillo-Katz binding-gating theorem and the non-separability of affinity and efficacy

In del Castillo and Katz's mechanism, agonist binding is followed by a conformational gating step; the active fraction is $E[A]/(K_A+(1+E)[A])$, so the half-maximal concentration $K_A/(1+E)$ mixes affinity and efficacy, which normalized dose-response curves cannot separate.

Let agonist $A$ bind a receptor $R$ with dissociation constant $K_A>0$ and let the complex isomerize to an active state, $A+R\rightleftharpoons AR\rightleftharpoons AR^*$, with gating constant $E=[AR^*]/[AR]>0$, at equilibrium with free agonist concentration $[A]\ge0$.

**Theorem (del Castillo and Katz, 1957; Colquhoun, 1998).** Under the hypotheses above the active fraction is

$$
p([A])=\frac{E[A]}{K_A+(1+E)[A]},\qquad p_{\max}=\frac{E}{1+E},\qquad \mathrm{EC}_{50}=\frac{K_A}{1+E} .
$$

The normalized curve $p/p_{\max}=[A]/(\mathrm{EC}_{50}+[A])$ depends on $(K_A,E)$ only through $K_A/(1+E)$, so if the response is observed only up to an unknown scale, affinity and efficacy cannot be determined separately from equilibrium data.

## Depends on

None.

## Proof depends on

- [Equilibrium occupancy of one class of independent binding sites](../../../biochemistry/molecular-foundations/ligand-binding-equilibria/single-class-binding-isotherm.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Two-step binding-gating mechanism and its equilibrium populations
2. Explicit active fraction, maximal response and half-maximal concentration in terms of affinity and efficacy
3. Non-identifiability of affinity and efficacy from normalized equilibrium concentration-response curves

## Sources

- [J. del Castillo and B. Katz, *Interaction at end-plate receptors between different choline derivatives*, Proc. R. Soc. Lond. B 146 (1957), 369-381](https://doi.org/10.1098/rspb.1957.0018)
- [D. Colquhoun, *Binding, gating, affinity and efficacy: the interpretation of structure-activity relationships for agonists and of the effects of mutating receptors*, Br. J. Pharmacol. 125 (1998), 923-947](https://doi.org/10.1038/sj.bjp.0702164)
