# One-reaction CFSTR atoms of multistationarity

This page looks at fully open networks with a single non-flow reaction. It asks which of them are minimal, under the relation of being an embedded network, among the networks that have multiple nondegenerate positive steady states.

**Setting.** A chemical reaction network with mass-action kinetics is **fully open** if it contains the inflow and outflow reactions $0 \rightleftarrows X_i$ for every species $X_i$. A *flow reaction* is an inflow $0 \to X_i$ or an outflow $X_i \to 0$. Every other reaction is a *non-flow reaction*. A *one-reaction fully open network* is a fully open network with either one irreversible non-flow reaction or one reversible non-flow reaction. Under mass-action kinetics, a reaction $y \to y'$ with positive rate constant $\kappa$ contributes $\kappa x^{y}(y'-y)$ to the rate of change of the concentration vector $x$. The network *admits multistationarity* (MSS) if for some choice of positive rate constants it has at least two positive steady states. A positive steady state is *nondegenerate* if the Jacobian matrix of the mass-action vector field at that point has image equal to the span of the reaction vectors. For a fully open network that span is the whole space, so the Jacobian is invertible. A network admits nondegenerate MSS if it has multiple positive steady states and they are nondegenerate. A network $N'$ is *embedded* in $N$ if it is obtained by removing some reactions and some species (deleting them from every complex). Reactions that become trivial are dropped. A fully open network is a *CFSTR atom of multistationarity* if it admits nondegenerate MSS and is minimal with respect to this embedding order among all fully open networks that admit nondegenerate MSS. A network *has such an atom as an embedded network* if some network embedded in it is a CFSTR atom of multistationarity.

**Notation.** $X$ and $Y$ denote two distinct species. In $a_1X \to a_2X$, the positive integers $a_1$ and $a_2$ are the stoichiometric coefficients of $X$ in the reactant and in the product complex. In $X + Y \to b_1X + b_2Y$, the positive integers $b_1$ and $b_2$ are the stoichiometric coefficients of $X$ and of $Y$ in the product complex.

**Theorem.** A one-reaction fully open network is a minimal multistationary network with respect to the embedding order (a CFSTR atom of multistationarity) if and only if its non-flow reaction is irreversible and of one of the two forms $a_1X \to a_2X$ $(a_2 > a_1 > 1)$, $X + Y \to b_1X + b_2Y$ $(b_1 > 1,\ b_2 > 1)$. A one-reaction fully open network has such an atom as an embedded network iff it admits nondegenerate MSS.

## Depends on

- [Mass-action vector field](../../../../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/mass-action-field.md)

## Proof depends on

- [One-reaction fully open networks: MSS criterion](one-reaction-fully-open-networks-mss-criterion.md)
- [Mass-action vector field](../../../../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/mass-action-field.md)

## Sources

- Badal Joshi, "Complete characterization by multistationarity of fully open networks with one non-flow reaction", Applied Mathematics and Computation 219 (2013), 6931–6945, <https://doi.org/10.1016/j.amc.2013.01.027>; numbering as in arXiv:1207.6018: Theorem 4.13.
