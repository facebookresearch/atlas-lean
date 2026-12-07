# The Boolean formula game decision problem is EXPTIME-complete

The input is a Boolean formula $\varphi$, a partition $\Gamma_1,\Gamma_2$ of its variables, and an initial truth assignment to those variables. Player 1 moves first and the players alternate. A move flips one variable in the moving player's part of the partition or leaves the assignment unchanged. Player 1 wins if $\varphi$ is true initially or becomes true after any move; Player 2 wins if $\varphi$ stays false forever. The decision problem of whether Player 2 has a winning strategy is EXPTIME-complete under polynomial-time many-one reductions. The ESSLLI notes call this decision problem Game1.

## Depends on

- [The class EXP](../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/exp.md)
- [Polynomial-time many-one reduction](../../../TheoryOfComputation/np-completeness/cook-levin/binary-encoding-of-cnf-formulas/poly-many-one-red.md)

## Proof depends on

None.

## Expansion

Separate the finite configuration game and its safety winning region, the exponential-time bound, and the hardness proof for the flip-or-pass move rule.

## Sources

- U. Sattler and T. Schneider, “Description Logics: a Nice Family of Logics — Complexity, Part 2”, ESSLLI, 18 August 2016, <https://esslli2016.unibz.it/wp-content/uploads/2015/10/Day4a-Complexity.pdf>, slides 19, 21 and 23 (initial assignment, all legal moves and the winning-strategy tree, including the test at the root), and slide 25 (EXPTIME-completeness theorem, crediting Stockmeyer and Chandra).
