# The Boolean formula game decision problem

An instance consists of a [Boolean formula](../../../../TheoryOfComputation/circuit-complexity/boolean-circuits/boolean-formulas-substitution-depth-and-size/boolean-formula.md) $\varphi$, a partition $\Gamma_1,\Gamma_2$ of its variables, and an initial truth assignment $v_0$. Player 1 moves first. The players alternate: on each turn, the player either flips one variable from their part of the partition or passes without changing the assignment. Player 1 wins if $\varphi$ is true at any position, including the initial one. Player 2 wins by keeping $\varphi$ false forever.

The decision problem asks whether Player 2 has a winning strategy. Such a strategy can be presented as a tree of plays rooted at the initial position: at Player 1's nodes the tree contains all legal moves, at Player 2's nodes it contains one legal move, and every assignment in the tree falsifies $\varphi$.

## Depends on

- [Boolean formula](../../../../TheoryOfComputation/circuit-complexity/boolean-circuits/boolean-formulas-substitution-depth-and-size/boolean-formula.md)
- [Evaluation of a Boolean formula](../../../../TheoryOfComputation/circuit-complexity/boolean-circuits/boolean-formulas-substitution-depth-and-size/eval.md)

## Proof depends on

None.

## Sources

- L. Chung, *Complexity of Unbounded Boolean Formula Games*, accepted M.S. thesis, MIT, February 2026, <https://erikdemaine.org/theses/lchungM.pdf>, Chapter 2, Definition 1 and the classification of $G_5$ (pp. 18–19), for disjoint variable sets, flip-or-pass moves, a single target formula and infinite play counted for Player 2.
- F. Baader, I. Horrocks, C. Lutz and U. Sattler, *Description Logics: A Textbook*, Oxford-hosted author draft, <https://www.cs.ox.ac.uk/people/ian.horrocks/dlbook/main.pdf>, §6.1.2 (pp. 69–70), for testing the initial and both players' positions and for the decision problem and the strategy tree. The ESSLLI 2016 lecture notes by U. Sattler and T. Schneider, “Complexity, Part 2”, [19 January 2025 archive snapshot](https://web.archive.org/web/20250119073711/https://esslli2016.unibz.it/wp-content/uploads/2015/10/Day4a-Complexity.pdf), slides 19, 21, 23 and 25, use the same convention.
