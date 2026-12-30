# The GR(1) game for advisory synthesis

Let $X$ and $Y$ be disjoint finite sets of Boolean variables. The environment chooses an input in $2^X$ and the system responds with an output in $2^Y$. In the convention of Li et al., a GR(1) specification is an implication $\psi^{\rm env}\to\psi^{\rm sys}$. Each side is the conjunction of an initial Boolean condition on $X\cup Y$, transition clauses $\mathbf G B$ and fairness clauses $\mathbf G\mathbf F C$.

Here $C$ tests the current valuation. The Boolean expression $B$ may also test next inputs, and on the system side it may test next outputs as well. The specification is **realizable** if a finite-state Mealy transducer satisfies the implication on every input word, using the current input for the current output.

In the associated game the states are valuations of $X\cup Y$. An initial state satisfies both initial conditions. A step from a current valuation consists of an environment input meeting its transition clauses followed by a system output meeting its transition clauses. The pair gives the next valuation. A play is a maximal such sequence from an initial state. The system wins exactly the infinite plays on which satisfaction of all environment fairness clauses implies satisfaction of all system fairness clauses. In particular a finite maximal play is an environment win in this convention.

## Depends on

- [Human-in-the-loop controller model](../human-in-the-loop-controller-model.md)
- [Formulas of linear temporal logic](../../../../Logic/temporal-logic/linear-temporal-logic/formula.md)
- [Satisfaction of LTL formulas on ω-words](../../../../Logic/temporal-logic/linear-temporal-logic/satisfies.md)
- [The always operator of LTL](../../../../Logic/temporal-logic/linear-temporal-logic/always.md)
- [Implication in LTL](../../../../Logic/temporal-logic/linear-temporal-logic/imp.md)
- [Realizability of specifications over infinite words](../../../../TheoryOfComputation/omega-automata-and-games/reactive-synthesis/realizability-of-specifications-over-infinite.md)
- [GR(1) condition on a sequence of states](../../../../TheoryOfComputation/omega-automata-and-games/reactive-synthesis/gr1-holds.md)

## Related topics

- [Game structure](../../../../TheoryOfComputation/omega-automata-and-games/reactive-synthesis/game-structure.md)
- [Winning strategy of the system in a GR(1) game](../../../../TheoryOfComputation/omega-automata-and-games/reactive-synthesis/wins-from.md)

## Sources

- W. Li, D. Sadigh, S. S. Sastry and S. A. Seshia, [*Synthesis for Human-in-the-Loop Control Systems*](https://sites.bu.edu/depend/files/2017/02/hilp-tacas14.pdf#page=7), TACAS 2014, §§4.1–4.3, pp. 6–8 (authors' pagination).
