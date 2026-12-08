# Lifting multistationarity from sub-CFSTRs

This page asks whether multiple steady states of a sub-CFSTR, a subnetwork of a continuous-flow stirred-tank reactor that is itself such a reactor and may involve fewer species, carry over to a fully open reactor that contains it, with rates taken from one fixed parametrized family of kinetics.

**Definitions.** A reaction network $G$ has species $\mathscr{S}$, complexes and reactions $\mathscr{R}$; its stoichiometric subspace is spanned by the reaction vectors $y' - y$ of its reactions $y \to y'$. A *subnetwork* uses a subset of the reactions; its species are those that occur in its reactions, which may be fewer than the species of $G$. A *stoichiometric compatibility class* is a set $(c + \bar S) \cap \mathbb{R}^{|\mathscr{S}|}_{\geq 0}$ for a positive vector $c$, where $\bar S$ is the stoichiometric subspace. A *CFSTR* (continuous-flow stirred-tank reactor) is a network that contains the outflow reaction $X_i \to 0$ for every one of its species $X_i$; it is *fully open* if it also contains every inflow reaction $0 \to X_i$. A *sub-CFSTR* is a subnetwork that is also a CFSTR. A *parametrized family of kinetics* on the species of $G$ assigns to each possible reaction $y \to y'$ a smooth rate function $R^{\kappa}(x)$ of the concentration vector $x$ and a rate constant $\kappa \geq 0$; it is a rate function for the reaction when $\kappa > 0$ and the zero function when $\kappa = 0$ (e.g. mass action). A positive steady state is *nondegenerate* if the image of the Jacobian of the vector field is the stoichiometric subspace. A network *admits multiple nondegenerate positive steady states* (is *multistationary*) if, for some rate constants, it has at least two positive steady states in one stoichiometric compatibility class at which the Jacobian is nonsingular on the stoichiometric subspace.

**Theorem.** Let $N$ be a sub-CFSTR of a fully open CFSTR $G$, and fix a parametrized family of kinetics on the species of $G$. If $N$ admits multiple nondegenerate positive steady states, so does $G$; that is, multistationarity lifts from a sub-CFSTR to a fully open CFSTR.

## Depends on

- [Stoichiometric subspace](../../../../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/stoichiometric-subspace.md)

## Proof depends on

- [Lifting multistationarity from subnetworks](lifting-multistationarity-from-subnetworks.md)

## Sources

- Badal Joshi and Anne Shiu, "Atoms of multistationarity in chemical reaction networks", Journal of Mathematical Chemistry (2012), <https://doi.org/10.1007/s10910-012-0072-0>; numbering as in arXiv:1108.5238: Corollary 3.6.
