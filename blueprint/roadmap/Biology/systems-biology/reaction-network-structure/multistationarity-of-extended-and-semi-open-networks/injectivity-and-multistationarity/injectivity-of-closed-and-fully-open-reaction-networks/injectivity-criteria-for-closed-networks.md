# Injectivity criteria for closed networks

This page concerns a closed chemical reaction network whose fully open extension, obtained by adding an outflow reaction for every species, is injective. It asks which checkable conditions on the network, on a Jacobian determinant and on its projected networks decide whether the closed network is itself injective, and whether its steady states are non-degenerate.

Let $\mathcal{N}$ be a chemical reaction network with species $S_1, \dots, S_n$, set of reactions $\mathcal{R}$, and reactions $y \to y'$ between complexes $y, y' \in \mathbb{Z}_{\ge 0}^n$. Its stoichiometric subspace is $\Gamma = \langle y' - y : y \to y' \rangle \subseteq \mathbb{R}^n$, of dimension $s$. For a rate vector $\kappa = (k_{y\to y'})_{y\to y'} \in \mathbb{R}_{>0}^{\mathcal{R}}$, the mass-action species formation rate is $f_\kappa(c) = \sum_{y\to y'} k_{y\to y'}\, c^{y}\,(y' - y)$, where $c^y = \prod_{i=1}^n c_i^{y_i}$. $J_c(f_\kappa)$ is the $n \times n$ Jacobian matrix of $f_\kappa$ at $c$. A network is **injective** if for every rate vector $\kappa$ and all distinct $a, b \in \mathbb{R}^n_{>0}$ with $a - b$ in its stoichiometric subspace, its species formation rate takes different values at $a$ and $b$. A positive steady state $c \in \mathbb{R}^n_{>0}$, with $f_\kappa(c) = 0$, is non-degenerate if $\ker J_c(f_\kappa) \cap \Gamma = \{0\}$.

Call $\mathcal{N}$ closed if $\Gamma \ne \mathbb{R}^n$, and let $d = n - s$. Let $\mathcal{N}^o$ be the **fully open network** obtained by adding an outflow reaction $S_i \to 0$ for every species lacking one, with species formation rate $g_{\kappa^o}$, where all added outflow rate constants equal $1$. That is, $\kappa^o$ agrees with $\kappa$ on the reactions of $\mathcal{N}$ and equals $1$ on the added outflow reactions. So, for fixed $c \in \mathbb{R}^n_{>0}$, $\det J_c(g_{\kappa^o})$ is a polynomial in the rate constants $k_{y\to y'}$ of $\mathcal{N}$.

For a set $I \subseteq \{1, \dots, n\}$ of $d$ species indices, let $\pi_I : \mathbb R^n \to \mathbb R^s$ be the coordinate projection forgetting the coordinates in $I$. The projected network $\mathcal N_I$ is the network on the $s$ species with indices not in $I$ whose reactions are the images $\pi_I(y) \to \pi_I(y')$ of the reactions of $\mathcal N$, with reactions $0 \to 0$ and repeated reactions removed.

**Theorem.** Let $\mathcal{N}$ be closed. Suppose $\mathcal{N}^o$ is injective. Then the following are equivalent:

1. $\mathcal{N}$ is injective;
2. as a polynomial in $\kappa$, $\det J_c(g_{\kappa^o})$ has at least one monomial of total degree $s$;
3. $\ker J_c(f_\kappa) \cap \Gamma = \{0\}$ for **some** single $\kappa$ and $c \in \mathbb{R}^n_{>0}$;
4. there are a set $I \subseteq \{1, \dots, n\}$ of $d$ species indices and $s$ reactions $y^i \to y'^i$ of the projected network $\mathcal{N}_I$ such that both $\{y^i - y'^i\}_{i \le s}$ and $\{y^i\}_{i \le s}$ are linearly independent.

When these hold, all steady states of $\mathcal{N}$ are non-degenerate.

## Depends on

- [Mass-action reaction rate](../../../complex-balancing-and-the-deficiency-zero-theore/rate.md)
- [Stoichiometric subspace](../../../../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/stoichiometric-subspace.md)
- [Mass-action vector field](../../../../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/mass-action-field.md)

## Proof depends on

- [Jacobian characterization of injectivity](jacobian-characterization-of-injectivity.md)

## Expansion

For a closed network, replacing $d$ rows of the Jacobian by a reduced basis of conservation laws gives an extended Jacobian. Its determinant is the degree-$s$ part of $(-1)^d \det J_c(g_{\kappa^o})$. Injectivity of $\mathcal{N}^o$ forces all coefficients of that polynomial to share a sign. So the degree-$s$ part is either identically zero or never zero, and this gives the equivalences. The two-site modification cycle fails the criterion, consistent with its known multistationarity.

## Sources

- Elisenda Feliu and Carsten Wiuf, "Preclusion of switch behavior in networks with mass-action kinetics", Applied Mathematics and Computation 219 (2012), 1449–1467, <https://doi.org/10.1016/j.amc.2012.07.048>; numbering as in arXiv:1109.5149: Theorem 9.1 and Corollary 9.2.
