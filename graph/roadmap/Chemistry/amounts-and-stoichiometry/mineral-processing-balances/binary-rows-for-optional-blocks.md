# Binary rows for optional block extraction

In the three-block model let $I=\{A,B,C\}$, with positive real tonnages
$w_i$ and nonnegative real capacities $K_1,K_2$. Fix any supplied
geomechanical predicate $P$ on assignments of each block to period 1,
period 2 or neither. A plan must satisfy $P$ as well as the tonnage bounds
and the requirement that extraction of $B$ needs earlier extraction of $A$.

Taking $x_{it}=1$ for a block $i$ assigned to period $t$ and $0$ otherwise
gives a bijection between these plans and the following binary arrays:

$$
\begin{aligned}
x_{i1}+x_{i2}&\le 1 &&(i\in I),\\
x_{B1}&=0, & x_{B2}&\le x_{A1},\\
\sum_{i\in I}w_i x_{it}&\le K_t &&(t=1,2).
\end{aligned}
$$

In addition, $P$ must hold on the assignment read from the array: a zero
row omits the block and otherwise the unique one gives its period.

On the selected blocks the rows have exactly one start each. With periods
1 and 2 labeled by start times 0 and 1, respectively, the start time is
$S_i=x_{i2}$ for each selected $i$. The two conditions on the row of $B$
are equivalent to requiring that if $B$ is selected then $A$ is selected
and the unit-duration precedence row $S_A+1\le S_B$ holds.

## Expansion

Formalize the inverse maps on assignments and arrays, including omitted
blocks and zero capacities. Transport $P$ unchanged in both directions.

## Depends on

- [Block extraction plans with precedence](three-block-extraction-in-two-periods.md)
- [Start and precedence rows for mandatory activities](start-and-precedence-rows-for-mandatory-activities.md)
- [Bijective function](../../../SetTheory/sets-functions-relations/functions-composition-and-inverses/bijective-function.md)

## Proof depends on

None.

## Sources

- The correspondence is derived here for the three-block model. O. Koné, C. Artigues, P. Lopez and M. Mongeau, [*Event-based MILP models for resource-constrained project scheduling problems*](https://www.math.univ-toulouse.fr/~mongeau/COR-authors.pdf), author version, §1.1, p. 4, (1), and §2.1, p. 5, (4), (6) and the expression after (9), supply only the mandatory start and precedence conventions.
