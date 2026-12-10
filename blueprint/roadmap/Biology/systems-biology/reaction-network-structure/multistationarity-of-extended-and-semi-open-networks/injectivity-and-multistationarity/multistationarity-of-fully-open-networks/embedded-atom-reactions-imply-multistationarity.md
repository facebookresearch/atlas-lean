# Embedded atom reactions imply multistationarity

This page gives a test for multistationarity of fully open networks with any number of non-flow reactions. It asks which small reactions guarantee multiple positive steady states when they are found inside a larger fully open network by deleting reactions and species.

**Setting.** A chemical reaction network with mass-action kinetics is **fully open** if it contains the inflow and outflow reactions $0 \rightleftarrows X_i$ for every species $X_i$. A *flow reaction* is an inflow $0 \to X_i$ or an outflow $X_i \to 0$. Every other reaction is a *non-flow reaction*. Under mass-action kinetics, a reaction $y \to y'$ with positive rate constant $\kappa$ contributes $\kappa x^{y}(y'-y)$ to the rate of change of the concentration vector $x$. The network *admits multistationarity* (MSS) if for some choice of positive rate constants it has at least two positive steady states. A network $N'$ is *embedded* in $N$ if it is obtained by removing some reactions and some species (deleting them from every complex). A fully open network *contains a reaction as an embedded network* if such removals leave the fully open network made of that reaction together with the inflows and outflows of its species.

**Notation.** $X$ and $Y$ denote two distinct species. In $a_1X \to a_2X$, the positive integers $a_1$ and $a_2$ are the stoichiometric coefficients of $X$ in the reactant and in the product complex. In $X + Y \to b_1X + b_2Y$, the positive integers $b_1$ and $b_2$ are the stoichiometric coefficients of $X$ and of $Y$ in the product complex.

**Theorem.** Consider the two reactions $a_1X \to a_2X$ with $a_2 > a_1 > 1$, and $X + Y \to b_1X + b_2Y$ with $b_1 > 1,\ b_2 > 1$. Then any fully open network, with any number of non-flow reactions, that contains one of these two reactions as an embedded network admits MSS.

## Depends on

- [Mass-action vector field](../../../../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/mass-action-field.md)

## Proof depends on

- [One-reaction fully open networks: MSS criterion](one-reaction-fully-open-networks-mss-criterion.md)
- [One-reaction CFSTR atoms of multistationarity](one-reaction-cfstr-atoms-of-multistationarity.md)
- [Mass-action vector field](../../../../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/mass-action-field.md)

## Expansion

Nondegenerate MSS lifts from an embedded network to the larger one (Joshi–Shiu), which gives the sufficient criterion for large networks.

## Sources

- Badal Joshi, "Complete characterization by multistationarity of fully open networks with one non-flow reaction", Applied Mathematics and Computation 219 (2013), 6931–6945, <https://doi.org/10.1016/j.amc.2013.01.027>; numbering as in arXiv:1207.6018: Theorem 4.14.
