# Lifting multistationarity from embedded networks

This page asks when multiple mass-action steady states of an embedded network, obtained from a reaction network by removing reactions and species, carry over to the whole network. The setting is a full-dimensional embedded network whose removed species each have a flow-type subnetwork in the larger network.

**Definitions.** A reaction network $G$ has species $\mathscr{S}$, complexes and reactions $\mathscr{R}$; its stoichiometric subspace $\bar S_G$ is spanned by the reaction vectors $y' - y$ of its reactions $y \to y'$. A *subnetwork* uses a subset of the reactions. An *embedded network* $N$ of $G$ is defined by a subset $S \subseteq \mathscr{S}$ of species and a subset $R \subseteq \mathscr{R}$ of reactions involving all species of $S$: it consists of the reactions of $R$ with every species outside $S$ deleted from the complexes (discarding trivial reactions). Its species set is $\mathscr{S}_N = S$ and $\bar S_N \subseteq \mathbb{R}^{|\mathscr{S}_N|}$ is its stoichiometric subspace. Under *mass-action* kinetics a reaction $y \to y'$ with rate constant $\kappa > 0$ has rate $\kappa \prod_i x_i^{y_i}$. A *stoichiometric compatibility class* is a set $(c + \bar S_G) \cap \mathbb{R}^{|\mathscr{S}|}_{\geq 0}$ for a positive vector $c$. A positive steady state is *nondegenerate* if the Jacobian of the vector field is nonsingular on the stoichiometric subspace; a nondegenerate steady state is *exponentially stable* if each of the $\dim \bar S_G$ nonzero eigenvalues of the Jacobian has negative real part. A network *admits multiple nondegenerate positive steady states* if, for some rate constants, it has at least two positive steady states in one stoichiometric compatibility class at which the Jacobian is nonsingular on the stoichiometric subspace. A *mass-action flow-type subnetwork* for a species $X_i$ is a nonempty subnetwork whose reactions involve only $X_i$ and which, for some rate constants, has $x_i = 1$ as a nondegenerate steady state (e.g. $X_i \rightleftarrows 0$). A *CFSTR* is a network that contains all outflow reactions $X_i \to 0$; it is *fully open* if it also contains all inflow reactions $0 \to X_i$, and an *embedded CFSTR* is an embedded network that is also a CFSTR.

**Theorem.** Let $N$ be an embedded network of $G$ such that (1) $\bar S_N = \mathbb{R}^{|\mathscr{S}_N|}$ (full-dimensional), and (2) every species of $G$ not in $N$ has a mass-action flow-type subnetwork in $G$. If $N$ admits multiple nondegenerate positive mass-action steady states (resp. multiple exponentially stable ones), so does $G$, and at least as many when finitely many. In particular, if $N$ is an embedded CFSTR of a fully open CFSTR $G$ (a network containing all inflow and outflow reactions $0 \rightleftarrows X_i$), multistationarity of $N$ lifts to $G$.

## Depends on

- [Stoichiometric subspace](../../../../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/stoichiometric-subspace.md)
- [Mass-action vector field](../../../../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/mass-action-field.md)

## Proof depends on

- [Lifting multistationarity from subnetworks](lifting-multistationarity-from-subnetworks.md)

## Expansion

The result is a perturbation argument. The deleted species are held near $1$ by their flow-type subnetworks run with large rate constants, so their concentrations act as nearly constant factors that can be absorbed into the rate constants of $N$; nondegenerate solutions persist. The hypothesis on stoichiometric subspaces ensures that the compatibility classes of the two networks match.

## Sources

- Badal Joshi and Anne Shiu, "Atoms of multistationarity in chemical reaction networks", Journal of Mathematical Chemistry (2012), <https://doi.org/10.1007/s10910-012-0072-0>; numbering as in arXiv:1108.5238: Theorem 4.2 and Corollary 4.6.
