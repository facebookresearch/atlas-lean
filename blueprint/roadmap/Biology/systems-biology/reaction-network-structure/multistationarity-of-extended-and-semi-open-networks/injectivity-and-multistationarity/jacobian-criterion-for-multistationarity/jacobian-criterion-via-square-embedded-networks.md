# Jacobian criterion via square embedded networks

This page asks when a continuous-flow stirred-tank reactor (CFSTR) network with mass-action kinetics passes the Jacobian criterion of Craciun and Feinberg. It looks at this question through the signs of the small square networks embedded in the network's non-flow reactions.

**Setting.** Consider a chemical reaction network with mass-action kinetics. It has species $X_1,\dots,X_s$ and reactions $y_j \to y_j'$, where $y_j, y_j' \in \mathbb{Z}_{\ge 0}^s$ are the reactant and product complexes. Its mass-action system is $\dot x = f(x) = \sum_j \kappa_j x^{y_j}(y_j' - y_j)$. Here $x = (x_1,\dots,x_s)$ are the concentrations, $\kappa_j > 0$ are the rate constants and $x^{y} = x_1^{y_1}\cdots x_s^{y_s}$.

A *flow reaction* is an *inflow* $0 \to X_i$ or an *outflow* $X_i \to 0$. Every other reaction is a *non-flow* reaction. A *CFSTR network* contains the outflow reaction $X_i \to 0$ for every species. Its *non-flow subnetwork* $G$ consists of all its non-flow reactions. Its *Jacobian determinant* $\mathrm{Jac}(\mathcal{N})$ is the determinant of the negative Jacobian of the mass-action system, a polynomial in the concentrations $x_i$ and rate constants $\kappa_j$. The network *passes the Jacobian criterion* if every term of this polynomial has positive coefficient.

For a *square* network $N$ with $n$ species and $n$ reactions $y_i \to y_i'$, let $M_N$ be the reactant matrix (rows $y_i$) and $R_N$ the reaction matrix (rows $y_i - y_i'$). Define the *orientation* $\mathrm{Or}(N) = \operatorname{sign}\big(\det M_N \det R_N\big) \in \{-1,0,1\}$. A reaction $y \to y'$ is *self-catalyzing* if some species $X_i$ has $0 < y_i < y'_i$ (as $A + B \to 2A + C$, with self-catalyst $A$).

A *$k$-square embedded network* of $G$ is obtained by choosing $k$ species and $k$ non-flow reactions involving all of them, and deleting all other species from those reactions. A *square embedded network* is a $k$-square embedded network for some $k$. A *generalized inflow* is a reaction $0 \to \sum_i a_iX_i$ with all $a_i \ge 0$. A *generalized outflow* is a reaction $aX_i \to bX_i$ with $0 \le b \le a$. A species *occurs in* a number of reactions counted with each pair of reversible reactions counted once.

**Theorem.** For a CFSTR $\mathcal{N}$ with non-flow subnetwork $G$, the following are equivalent: (1) $\mathcal{N}$ passes the Jacobian criterion; (2) every square embedded network of $G$ has nonnegative orientation; (3) $G$ has no self-catalyzing reaction, and every square embedded network of $G$ that has no inflows, outflows, generalized inflows $0 \to \sum a_iX_i$ or generalized outflows $aX_i \to bX_i$ ($0 \le b \le a$), and in which each species occurs in at least two reactions, has nonnegative orientation.

## Depends on

- [Mass-action vector field](../../../../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/mass-action-field.md)

## Proof depends on

None.

## Expansion

By the Cauchy–Binet expansion, the coefficient of each monomial in $\mathrm{Jac}(\mathcal{N})$ is a sum of products $\det M_N\det R_N$ over square embedded networks, and outflows contribute diagonal identity blocks. So all coefficients are positive exactly when no embedded square network has negative orientation. Pivots in $M_N$ or $R_N$ (rows or columns with a single nonzero entry) let one expand the determinants and delete the corresponding species and reaction. A self-catalyzing reaction alone already gives a negative $1$-square orientation.

## Sources

- Badal Joshi and Anne Shiu, "Simplifying the Jacobian Criterion for Precluding Multistationarity in Chemical Reaction Networks", SIAM Journal on Applied Mathematics 72 (2012), 857–876, <https://doi.org/10.1137/110837206>; numbering as in arXiv:1106.1578: Theorem 4.9.
