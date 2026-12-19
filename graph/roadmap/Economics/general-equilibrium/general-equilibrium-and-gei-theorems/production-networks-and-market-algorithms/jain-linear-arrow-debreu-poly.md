# Jain polynomial-time linear Arrow-Debreu equilibrium

Jain characterized equilibria of linear Arrow-Debreu exchange markets by a system of convex constraints in logarithms of prices and allocations, and used the ellipsoid method to compute an exact equilibrium in time polynomial in the input size.

**Setting.** Use the linear exchange economy of Gale's theorem with rational data $a_{ij},w_{ij}$, and let $\langle E\rangle$ be the total bit length of the data. Assume the economy is irreducible, so an equilibrium with $p\gg 0$ exists. Normalize total endowment of each good to $1$ by rescaling units.

**Theorem (Jain 2007).** There is a finite system of convex inequalities in variables $(\log p_j)_j$ and allocations $(x_{ij})$ whose feasible points are exactly the equilibria up to price scaling. The ellipsoid method applied to this system, followed by rounding to a vertex of an associated polyhedron, computes an equilibrium with rational prices and allocations in time polynomial in $\langle E\rangle$.

## Expansion

- Express optimality as: every good trader $i$ buys maximizes bang per buck $a_{ij}/p_j$, and spending equals income $p\cdot w_i$.
- Write $p_j=e^{q_j}$ and impose $\sum_j a_{ij}x_{ij}\ge a_{ik}\sum_j w_{ij}e^{q_j-q_k}$ for every trader $i$ and good $k$, together with nonnegativity and goods clearing. The right-hand sides are convex. The inequalities imply each trader spends at least their income; goods clearing makes total spending equal total income, so each trader spends exactly their income and is optimal.
- Bound the bit size of a rational equilibrium, giving a ball of polynomial radius and a volume lower bound for the ellipsoid method.
- Round a near-feasible point to an exact equilibrium using the polyhedral structure once the set of tight bang-per-buck edges is fixed.

## Depends on

- [Gale existence condition for the linear exchange model](gale-linear-exchange-existence.md)

## Proof depends on

None.

## Sources

- Jain, K. (2007). [A polynomial time algorithm for computing an Arrow-Debreu market equilibrium for linear utilities, *SIAM Journal on Computing* 37, 303-318](https://doi.org/10.1137/s0097539705447384).
