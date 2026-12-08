# Lifting multistationarity from subnetworks

This page asks when multiple steady states of a subnetwork carry over to the larger reaction network that contains it. The setting is a subnetwork that keeps some of the reactions of a network and has the same stoichiometric subspace, with rates taken from one fixed parametrized family of kinetics.

**Definitions.** A reaction network $G$ has species $\mathscr{S}$, complexes and reactions $\mathscr{R}$; its stoichiometric subspace $\bar S_G$ is spanned by the reaction vectors $y' - y$ of its reactions $y \to y'$. A *subnetwork* $N$ of $G$ uses a subset of the reactions, and $\bar S_N$ is its stoichiometric subspace. A *stoichiometric compatibility class* is a set $(c + \bar S_G) \cap \mathbb{R}^{|\mathscr{S}|}_{\geq 0}$ for a positive vector $c$. A *parametrized family of kinetics* assigns to each possible reaction $y \to y'$ on the species a smooth rate function $R^{\kappa}(x)$ of the concentration vector $x$ and a rate constant $\kappa \geq 0$; it is a rate function for the reaction when $\kappa > 0$ and the zero function when $\kappa = 0$ (e.g. mass action, with rate $\kappa \prod_i x_i^{y_i}$). A positive steady state is *nondegenerate* if the Jacobian of the vector field is nonsingular on the stoichiometric subspace, that is, its image is the stoichiometric subspace; a nondegenerate steady state is *exponentially stable* if each of the $\dim \bar S_G$ nonzero eigenvalues of the Jacobian has negative real part. A network *admits multiple nondegenerate positive steady states* if, for some rate constants, it has at least two positive steady states in one stoichiometric compatibility class at which the Jacobian is nonsingular on the stoichiometric subspace; it admits *multiple exponentially stable positive steady states* if such steady states can be found that are exponentially stable. A reaction $y \to y'$ is *made reversible* by adding its reverse reaction $y' \to y$ to the network.

**Theorem.** Let $N$ be a subnetwork of $G$ with the same stoichiometric subspace, $\bar S_N = \bar S_G$, and fix a parametrized family of kinetics (e.g. mass action). If $N$ admits multiple nondegenerate positive steady states, so does $G$, and at least as many when $N$ has finitely many; the same holds for multiple exponentially stable positive steady states. In particular multistationarity lifts when irreversible reactions are made reversible.

## Depends on

- [Stoichiometric subspace](../../../../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/stoichiometric-subspace.md)

## Proof depends on

None.

## Expansion

The result is a perturbation argument. Adding reactions with small rate constants $\varepsilon\kappa$ to $N$ perturbs the steady-state equations restricted to the common stoichiometric class; nondegenerate steady states persist by the implicit function theorem, and exponential stability is an open condition. The hypothesis on stoichiometric subspaces ensures that the compatibility classes of the two networks match.

## Sources

- Badal Joshi and Anne Shiu, "Atoms of multistationarity in chemical reaction networks", Journal of Mathematical Chemistry (2012), <https://doi.org/10.1007/s10910-012-0072-0>; numbering as in arXiv:1108.5238: Theorem 3.1 and Corollary 3.5.
