# Gilboa-Zemel NP-hardness of Nash equilibrium questions

Gilboa and Zemel show that natural questions about the Nash equilibria of two-player games, such as guaranteed payoffs, support membership and uniqueness, are computationally intractable, while the same questions for correlated equilibria are easy.

**Setting.** A two-player game is given by rational $m\times k$ payoff matrices $(A,B)$ in binary. A mixed equilibrium is a pair $(x,y)$ of mixed strategies with $x^\top Ay\ge e_a^\top Ay$ for every row $a$ and $x^\top By\ge x^\top Be_b$ for every column $b$, where $e_a,e_b$ are unit vectors. Decision problems receive $(A,B)$ and, where needed, a rational $r$ or a pure strategy $s$.

**Theorem (Gilboa–Zemel 1989).** For two-player games the following problems are NP-complete: whether some Nash equilibrium gives every player expected payoff at least $r$; whether some Nash equilibrium plays a given pure strategy $s$ with positive probability; whether some Nash equilibrium plays $s$ with probability zero. Deciding whether the game has a unique Nash equilibrium is co-NP-complete. The corresponding questions for correlated equilibria are solvable in polynomial time.

Membership uses the fact that, once supports are guessed, the equilibria with those supports form a polytope

$$
\{(x,y):\ x,y\ \text{supported on the guessed sets and satisfying the linear equilibrium inequalities}\},
$$

so each side condition becomes a linear feasibility problem.

## Expansion

- Show membership in NP by guessing supports and solving a linear program; non-uniqueness has a certificate consisting of two distinct equilibria of polynomial size.
- Reduce from satisfiability: build a game with strategies for literals, variables and clauses that always has a default pure equilibrium, and has another equilibrium with the required property exactly when the formula is satisfiable.
- The same construction gives co-NP-hardness of uniqueness; correlated equilibria form a polytope given by polynomially many linear inequalities, so the analogous questions are linear programs.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Gilboa, I., and Zemel, E. (1989). Nash and correlated equilibria: some complexity considerations. Games and Economic Behavior 1, 80-93](https://doi.org/10.1016/0899-8256(89)90006-7)
