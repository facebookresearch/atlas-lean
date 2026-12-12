# Eaves finite algorithm for linear exchange

Eaves wrote the equilibrium conditions of the linear exchange model as a linear complementarity problem; Lemke's complementary pivot algorithm solves it in finitely many pivots whenever an equilibrium exists, which also yields rational equilibria for rational data.

**Setting.** Use the linear exchange economy of Gale's theorem, with data $a_{ij}$ and $w_{ij}$. A linear complementarity problem asks for $z\in\mathbb{R}^d$ with

$$
w=Mz+q\ge 0,\qquad z\ge 0,\qquad z\cdot w=0,
$$

for a given matrix $M$ and vector $q$.

**Theorem (Eaves 1976).** There are $M$ and $q$, of size polynomial in $N$ and $M$ and computed from the data by rational operations, such that solutions of the linear complementarity problem correspond to equilibria of the economy, up to normalization of prices. If the economy has an equilibrium, Lemke's algorithm applied to this problem terminates after finitely many pivots at a solution, hence at an equilibrium. Consequently, an economy with rational data that has an equilibrium has one with rational prices and allocations.

## Expansion

- Write optimality of trader $i$ through bang-per-buck conditions $a_{ij}/p_j\le\beta_i^{-1}$ with complementary slackness, and linearize by using money spent $p_jx_{ij}$ as variables.
- Add market-clearing and budget equations to obtain an LCP with a covering vector for Lemke's method.
- Show Lemke's path cannot end on a secondary ray when an equilibrium exists, so it terminates at a complementary solution.
- Basic solutions of an LCP with rational data are rational, giving rational equilibria.

## Depends on

- [Gale existence condition for the linear exchange model](gale-linear-exchange-existence.md)

## Proof depends on

None.

## Sources

- Eaves, B. C. (1976). [A finite algorithm for the linear exchange model, *Journal of Mathematical Economics* 3, 197-203](https://doi.org/10.1016/0304-4068(76)90028-8).
