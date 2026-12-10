# Network reduction for the Jacobian criterion

This page asks which reactions and species can be removed from a CFSTR network with mass-action kinetics before testing whether it passes the Jacobian criterion of Craciun and Feinberg. The aim is to check fewer and smaller embedded networks.

**Setting.** Consider a chemical reaction network with mass-action kinetics. It has species $X_1,\dots,X_s$ and reactions $y_j \to y_j'$, where $y_j, y_j' \in \mathbb{Z}_{\ge 0}^s$ are the reactant and product complexes. Its mass-action system is $\dot x = f(x) = \sum_j \kappa_j x^{y_j}(y_j' - y_j)$. Here $x = (x_1,\dots,x_s)$ are the concentrations, $\kappa_j > 0$ are the rate constants and $x^{y} = x_1^{y_1}\cdots x_s^{y_s}$.

An *inflow* is a reaction $0 \to X_i$, and an *outflow* is a reaction $X_i \to 0$. These are the flow reactions, and every other reaction is a *non-flow* reaction. A *CFSTR network* contains the outflow reaction $X_i \to 0$ for every species. Its *Jacobian determinant* $\mathrm{Jac}(\mathcal{N})$ is the determinant of the negative Jacobian of the mass-action system, a polynomial in the concentrations $x_i$ and rate constants $\kappa_j$. The network *passes the Jacobian criterion* if every term of this polynomial has positive coefficient.

A *generalized inflow* is a reaction $0 \to \sum_i a_iX_i$ with all $a_i \ge 0$. A *one-species reaction* has the form $aX_i \to bX_i$. A *non-reactant species* appears in no reactant complex. A species *occurs in exactly one reaction* if it appears in only one reaction, or only in one pair of reversible reactions. A species $X_i$ is a *self-catalyst* of a reaction $y \to y'$, and is then called self-catalytic, if $0 < y_i < y'_i$. To delete a reaction is to remove it from the network. To delete a species is to remove it from every complex.

For a *square* network $N$ with $n$ species and $n$ reactions $y_i \to y_i'$, let $M_N$ be the reactant matrix (rows $y_i$) and $R_N$ the reaction matrix (rows $y_i - y_i'$). Define the *orientation* $\mathrm{Or}(N) = \operatorname{sign}\big(\det M_N \det R_N\big) \in \{-1,0,1\}$. A *$k$-square embedded network* of a network is obtained by choosing $k$ species and $k$ of its non-flow reactions involving all of them, and deleting all other species from those reactions. A *square embedded network* is a $k$-square embedded network for some $k$.

**Theorem.** Let $\mathcal{N}$ be a CFSTR. In testing whether $\mathcal{N}$ passes the Jacobian criterion, one may first delete inflows, outflows, generalized inflows, one-species reactions $aX_i \to bX_i$ with $b < a$, non-reactant species, and species occurring in exactly one reaction (unless self-catalytic) without changing the outcome. That is, if $\mathcal{N}^{\mathrm{red}}$ is obtained from $\mathcal{N}$ by any of these deletions, then $\mathcal{N}$ passes the Jacobian criterion if and only if every square embedded network of $\mathcal{N}^{\mathrm{red}}$ has nonnegative orientation.

## Depends on

- [Mass-action vector field](../../../../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/mass-action-field.md)

## Proof depends on

- [Jacobian criterion via square embedded networks](jacobian-criterion-via-square-embedded-networks.md)

## Expansion

Pivots in $M_N$ or $R_N$ (rows or columns with a single nonzero entry) let one expand the determinants and delete the corresponding species and reaction, and this justifies the reduction steps.

## Sources

- Badal Joshi and Anne Shiu, "Simplifying the Jacobian Criterion for Precluding Multistationarity in Chemical Reaction Networks", SIAM Journal on Applied Mathematics 72 (2012), 857–876, <https://doi.org/10.1137/110837206>; numbering as in arXiv:1106.1578: Theorem 4.11.
