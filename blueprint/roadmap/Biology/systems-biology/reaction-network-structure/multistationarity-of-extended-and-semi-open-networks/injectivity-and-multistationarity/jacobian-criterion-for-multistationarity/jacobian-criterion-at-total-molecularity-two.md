# Jacobian criterion at total molecularity two

This page concerns CFSTR networks with mass-action kinetics in which each species occurs with small total stoichiometric weight across the non-flow reactions. It asks whether such networks pass the Jacobian criterion of Craciun and Feinberg, and so preclude multiple steady states.

**Setting.** Consider a chemical reaction network with mass-action kinetics. It has species $X_1,\dots,X_s$ and reactions $y_j \to y_j'$, where $y_j, y_j' \in \mathbb{Z}_{\ge 0}^s$ are the reactant and product complexes. The number $y_{ji}$ (respectively $y'_{ji}$) is the stoichiometric coefficient of $X_i$ in $y_j$ (respectively $y_j'$). Its mass-action system is $\dot x = f(x) = \sum_j \kappa_j x^{y_j}(y_j' - y_j)$. Here $x = (x_1,\dots,x_s)$ are the concentrations, $\kappa_j > 0$ are the rate constants and $x^{y} = x_1^{y_1}\cdots x_s^{y_s}$. A *positive steady state* is a vector $\bar x \in \mathbb{R}^s_{>0}$ with $f(\bar x) = 0$.

A *flow reaction* is an inflow $0 \to X_i$ or an outflow $X_i \to 0$. Every other reaction is a *non-flow* reaction. A *CFSTR network* contains the outflow reaction $X_i \to 0$ for every species. Its *Jacobian determinant* is the determinant of the negative Jacobian of the mass-action system, a polynomial in the concentrations $x_i$ and rate constants $\kappa_j$. The network *passes the Jacobian criterion* if every term of this polynomial has positive coefficient. By Craciun and Feinberg, a CFSTR that passes cannot be multistationary. A network *has no multiple steady states* if for no choice of rate constants does it have two positive steady states.

The *total molecularity* of a species is $\mathrm{TM}(X_i) = \sum_j (y_{ji} + y'_{ji})$, summing over non-flow reactions, a reversible pair counted once.

**Theorem.** If every species of a CFSTR has total molecularity $\mathrm{TM}(X_i) \le 2$, then the CFSTR passes the Jacobian criterion and has no multiple steady states.

## Depends on

- [Mass-action vector field](../../../../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/mass-action-field.md)

## Proof depends on

- [Jacobian criterion via square embedded networks](jacobian-criterion-via-square-embedded-networks.md)

## Expansion

When each species appears with total multiplicity at most two, the surviving square networks are cycles. Their orientation can be computed directly, and it is never negative.

## Sources

- Badal Joshi and Anne Shiu, "Simplifying the Jacobian Criterion for Precluding Multistationarity in Chemical Reaction Networks", SIAM Journal on Applied Mathematics 72 (2012), 857–876, <https://doi.org/10.1137/110837206>; numbering as in arXiv:1106.1578: Theorem 5.1.
