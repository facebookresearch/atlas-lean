# Devanur-Garg-Vegh rational convex program for linear exchange

Devanur, Garg and Vegh gave a convex program whose optimal solutions are exactly the equilibria of linear Arrow-Debreu exchange markets and which always has rational optimal solutions, an analogue of the Eisenberg-Gale program for Fisher markets.

**Setting.** Use the linear exchange economy of Gale's theorem with rational data, and assume it is irreducible, so equilibria exist with $p\gg 0$. A convex program is rational if, whenever its data are rational, it has an optimal solution with rational entries whose bit length is polynomial in the data.

**Theorem (Devanur, Garg and Vegh 2016).** There is a convex program in variables for prices, allocations and per-trader bang-per-buck levels, with linear constraints and a separable convex objective, such that every optimal solution yields an equilibrium and every equilibrium arises from an optimal solution, up to price scaling. The program is rational.

**Consequences.** Rational equilibria exist for rational data, and an equilibrium can be computed in polynomial time by convex optimization followed by rounding.

## Expansion

- Encode each trader's optimality through bang-per-buck variables and spending, as in the Eisenberg-Gale program, adapted to income $p\cdot w_i$ determined by prices.
- Choose a separable convex objective whose optimality conditions, via KKT, reproduce budget balance and market clearing.
- Show the optimal value certifies equilibrium and conversely build an optimal solution from any equilibrium.
- Prove rationality: fixing the support of optimal allocations reduces optimality to a linear system with rational solutions.

## Depends on

- [Gale existence condition for the linear exchange model](gale-linear-exchange-existence.md)

## Proof depends on

None.

## Sources

- Devanur, N. R., Garg, J. and Vegh, L. A. (2016). [A rational convex program for linear Arrow-Debreu markets, *ACM Transactions on Economics and Computation* 5(1), Article 6](https://doi.org/10.1145/2930658).
