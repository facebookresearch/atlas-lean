# At most one steady state at molecularity two

This page concerns weakly reversible reaction networks with mass-action kinetics, not necessarily CFSTRs, in which each species has total molecularity at most two. It asks how many positive steady states such a network can have in one stoichiometric compatibility class.

**Setting.** Consider a chemical reaction network with mass-action kinetics. It has species $X_1,\dots,X_s$ and reactions $y_j \to y_j'$, where $y_j, y_j' \in \mathbb{Z}_{\ge 0}^s$ are the reactant and product complexes. The number $y_{ji}$ (respectively $y'_{ji}$) is the stoichiometric coefficient of $X_i$ in $y_j$ (respectively $y_j'$). Its mass-action system is $\dot x = f(x) = \sum_j \kappa_j x^{y_j}(y_j' - y_j)$. Here $x = (x_1,\dots,x_s)$ are the concentrations, $\kappa_j > 0$ are the rate constants and $x^{y} = x_1^{y_1}\cdots x_s^{y_s}$.

A *positive steady state* is a vector $\bar x \in \mathbb{R}^s_{>0}$ with $f(\bar x) = 0$. The *stoichiometric compatibility class* of a positive vector $x$ is the set of positive vectors $x'$ such that $x' - x$ lies in the span of the reaction vectors $y_j' - y_j$.

The network is *weakly reversible* if for each reaction $y \to y'$ there is a sequence of reactions leading from $y'$ back to $y$. A *flow reaction* is an inflow $0 \to X_i$ or an outflow $X_i \to 0$. Every other reaction is a *non-flow* reaction. A *CFSTR* is a network that contains the outflow $X_i \to 0$ for every species. The *total molecularity* of a species is $\mathrm{TM}(X_i) = \sum_j (y_{ji} + y'_{ji})$, summing over non-flow reactions, a reversible pair counted once.

**Theorem.** For every weakly reversible network (not necessarily a CFSTR) whose species all have total molecularity at most two, for all rate constants there is at most one positive steady state in each stoichiometric compatibility class.

The qualifier "in each stoichiometric compatibility class" cannot be dropped. Take $A\rightleftharpoons B$, with rate constants $\kappa_1$ for $A\to B$ and $\kappa_2$ for $B\to A$. It is weakly reversible with total molecularity one, and $(a,\kappa_1a/\kappa_2)$ is a positive steady state for every $a>0$.

## Depends on

- [Mass-action vector field](../../../../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/mass-action-field.md)
- [Weakly reversible reaction network](../../../../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/is-weakly-reversible.md)

## Proof depends on

- [Jacobian criterion at total molecularity two](jacobian-criterion-at-total-molecularity-two.md)

## Expansion

Augment the network by all outflows $X_i \to 0$. The result is a CFSTR, and its species still have total molecularity at most two, because outflows are flow reactions. So it passes the Jacobian criterion. Results of Craciun and Feinberg (their Theorem 8.2 and Corollary 8.3) apply to the weakly reversible network augmented in this way. They exclude two positive steady states in the same stoichiometric compatibility class.

## Sources

- Badal Joshi and Anne Shiu, "Simplifying the Jacobian Criterion for Precluding Multistationarity in Chemical Reaction Networks", SIAM Journal on Applied Mathematics 72 (2012), 857–876, <https://doi.org/10.1137/110837206>; numbering as in arXiv:1106.1578: Corollary 5.2.
