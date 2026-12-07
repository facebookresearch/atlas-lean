# The Boolean formula game decision problem is EXPTIME-complete

Deciding whether Player 2 has a winning strategy in the [Boolean formula game](boolean-formula-game-dec.md) is EXPTIME-complete under polynomial-time many-one reductions.

## Depends on

- [The Boolean formula game decision problem](boolean-formula-game-dec.md)
- [The class EXP](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/exp.md)
- [Polynomial-time many-one reduction](../../../../TheoryOfComputation/np-completeness/cook-levin/binary-encoding-of-cnf-formulas/poly-many-one-red.md)

## Proof depends on

None.

## Expansion

Separate the finite configuration game and its safety winning region, the exponential-time bound, and the hardness proof for the flip-or-pass move rule. Relate the stated convention (including the initial position and both players' positions) to Stockmeyer and Chandra's $G_5$ and its source hardness proof.

## Sources

- L. Chung, *Complexity of Unbounded Boolean Formula Games*, accepted M.S. thesis, MIT, February 2026, <https://erikdemaine.org/theses/lchungM.pdf>, Chapter 2 (pp. 17–19), the EXPTIME-complete $G_5$ of Stockmeyer and Chandra and the convention that an infinite play is a win for Player 2.
- L. J. Stockmeyer and A. K. Chandra, “Provably Difficult Combinatorial Games”, *SIAM Journal on Computing* 8(2):151–174, 1979, <https://doi.org/10.1137/0208013>, abstract (source of the exponential-time completeness results under logspace reductions). U. Sattler and T. Schneider, “Description Logics: a Nice Family of Logics — Complexity, Part 2”, ESSLLI, 18 August 2016, [19 January 2025 archive snapshot](https://web.archive.org/web/20250119073711/https://esslli2016.unibz.it/wp-content/uploads/2015/10/Day4a-Complexity.pdf), slides 19, 23 and 25, state the conventions and theorem for the safety formulation above.
