# Jacobian characterization of injectivity

This page asks when the mass-action species formation rate of a chemical reaction network takes distinct values at distinct points of each stoichiometric class for every choice of rate constants. It also asks how this property can be read off the Jacobian of the rate function on the stoichiometric subspace, and what it implies for degenerate steady states.

Let $\mathcal{N}$ be a chemical reaction network with $n$ species, set of reactions $\mathcal{R}$, and reactions $y \to y'$ between complexes $y, y' \in \mathbb{Z}_{\ge 0}^n$. Its stoichiometric subspace is $\Gamma = \langle y' - y : y \to y' \rangle \subseteq \mathbb{R}^n$. For a rate vector $\kappa = (k_{y\to y'})_{y\to y'} \in \mathbb{R}_{>0}^{\mathcal{R}}$ of positive rate constants, the mass-action species formation rate is $f_\kappa(c) = \sum_{y\to y'} k_{y\to y'}\, c^{y}\,(y' - y)$, where $c^y = \prod_{i=1}^n c_i^{y_i}$. $J_c(f_\kappa)$ is the $n \times n$ Jacobian matrix of $f_\kappa$ at $c$. The stoichiometric class of $c_0 \in \mathbb{R}^n_{>0}$ is $(c_0 + \Gamma) \cap \mathbb{R}^n_{>0}$. A positive steady state is a point $c \in \mathbb{R}^n_{>0}$ with $f_\kappa(c) = 0$. It is degenerate if $\ker J_c(f_\kappa) \cap \Gamma \ne \{0\}$.

The network is **injective** if for every $\kappa$ and all distinct $a, b \in \mathbb{R}^n_{>0}$ with $a - b \in \Gamma$ one has $f_\kappa(a) \ne f_\kappa(b)$. Then each stoichiometric class contains at most one positive steady state for every choice of rate constants.

**Theorem.** $\mathcal{N}$ is injective if and only if $\ker J_c(f_\kappa) \cap \Gamma = \{0\}$ for all $c \in \mathbb{R}^n_{>0}$ and all $\kappa$. Consequently an injective network has no degenerate positive steady states.

## Depends on

- [Mass-action reaction rate](../../../complex-balancing-and-the-deficiency-zero-theore/rate.md)
- [Stoichiometric subspace](../../../../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/stoichiometric-subspace.md)
- [Mass-action vector field](../../../../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/mass-action-field.md)

## Proof depends on

None.

## Expansion

If $f_\kappa(a) = f_\kappa(b)$ with $a - b = \gamma \in \Gamma$, take the logarithmic means $c_i = (a_i - b_i)/\log(a_i/b_i)$. Then $a^y - b^y$ has the sign of $y \ast_c \gamma$, where $y \ast_c \gamma = \sum_i y_i \gamma_i / c_i$. Rescaling the rate constants converts the difference into a Jacobian kernel vector, and conversely.

## Sources

- Elisenda Feliu and Carsten Wiuf, "Preclusion of switch behavior in networks with mass-action kinetics", Applied Mathematics and Computation 219 (2012), 1449–1467, <https://doi.org/10.1016/j.amc.2012.07.048>; numbering as in arXiv:1109.5149: Section 5, Theorem 5.3 and Corollary 5.5.
