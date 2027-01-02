# Binary precedence rows and start-time precedence on selected blocks

Let $I = \{A, B, C\}$ and let $x_{it} \in \{0, 1\}$ ($i \in I$, $t \in \{1, 2\}$)
be a binary array satisfying $x_{i1} + x_{i2} \le 1$ for every $i \in I$. Call a
block $i$ selected when $x_{i1} + x_{i2} = 1$. Labeling periods 1 and 2 by start
times $0$ and $1$, define the start time of a selected block $i$ by $S_i = x_{i2}$.

Then the two binary precedence conditions $x_{B1} = 0$ and $x_{B2} \le x_{A1}$ hold
if and only if whenever $B$ is selected, $A$ is also selected and the unit-duration
precedence row $S_A + 1 \le S_B$ holds.

If $B$ is omitted ($x_{B1} = x_{B2} = 0$), both sides hold vacuously. If $B$ is in
period 1 ($S_B = 0$), both sides fail. If $B$ is in period 2 ($S_B = 1$), both sides
hold precisely when $x_{A1} = 1$ (so $A$ is selected with $S_A = 0$).

## Depends on

- [Block extraction plans with precedence](three-block-extraction-in-two-periods.md)
- [Start and precedence rows for mandatory activities](start-and-precedence-rows-for-mandatory-activities.md)

## Proof depends on

None.

## Sources

- Derived here for the three-block model; O. Koné, C. Artigues, P. Lopez and M. Mongeau, [*Event-based MILP models for resource-constrained project scheduling problems*](https://www.math.univ-toulouse.fr/~mongeau/COR-authors.pdf), author version, §1.1, p. 4, (1), and §2.1, p. 5, (4), (6) and the expression after (9), supply only the mandatory start and precedence conventions.
