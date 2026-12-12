# Widening and narrowing operators on a partial order

On a partially ordered set a binary **widening** $\nabla$ bounds both its arguments above. For every increasing chain $x_0\le x_1\le\cdots$, the sequence $y_0=x_0$, $y_{i+1}=y_i\nabla x_{i+1}$ is not strictly increasing at every step.

A binary **narrowing** $\Delta$ satisfies $b\le a\Delta b\le a$ whenever $b\le a$. For every decreasing chain $x_0\ge x_1\ge\cdots$, the sequence $y_0=x_0$, $y_{i+1}=y_i\Delta x_{i+1}$ is not strictly decreasing at every step. The operators are not required to be lattice join and meet. These are chain conditions on the operators; the iterations that use them are separate statements.

## Depends on

No separate prerequisite page; the objects used are specified above.

## Proof depends on

Definitions only.

## Sources

- P. Cousot and R. Cousot, [*Comparing the Galois Connection and Widening/Narrowing Approaches to Abstract Interpretation*](https://cs.nyu.edu/~pcousot/publications.www/CousotCousot-PLILP-92-LNCS-n631-p269--295-1992.pdf), PLILP 1992, §4, conditions (6)–(8), (10)–(11).
