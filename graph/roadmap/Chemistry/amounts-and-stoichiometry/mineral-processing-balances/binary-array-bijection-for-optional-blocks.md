# Bijection between optional block extraction plans and binary arrays

In the three-block model let $I = \{A, B, C\}$, with positive real tonnages $w_i$
and nonnegative real capacities $K_1, K_2$. Fix any supplied geomechanical predicate
$P$ on assignments of each block to period 1, period 2, or neither. A feasible plan
satisfies $P$, the period tonnage bounds, and the requirement that extracting $B$
needs earlier extraction of $A$.

Encoding a plan by setting $x_{it} = 1$ when block $i$ is assigned to period $t$ and
$0$ otherwise gives a bijection onto binary arrays $x_{it} \in \{0, 1\}$
($i \in I$, $t \in \{1, 2\}$) satisfying

$$
\begin{aligned}
x_{i1} + x_{i2} &\le 1 &&(i \in I), \\
x_{B1} &= 0, & x_{B2} &\le x_{A1}, \\
\sum_{i \in I} w_i x_{it} &\le K_t &&(t = 1, 2),
\end{aligned}
$$

together with $P$ evaluated on the decoded assignment (where a zero row $(0, 0)$ omits
the block and otherwise the unique $1$ selects its period). The inverse map decodes
each row in this way and transports $P$ unchanged in both directions. When $K_t = 0$,
positivity of every $w_i$ forces $x_{it} = 0$ for all $i \in I$.

## Depends on

- [Block extraction plans with precedence](three-block-extraction-in-two-periods.md)
- [Bijective function](../../../SetTheory/sets-functions-relations/functions-composition-and-inverses/bijective-function.md)

## Proof depends on

None.

## Sources

- Derived here for the three-block model.
