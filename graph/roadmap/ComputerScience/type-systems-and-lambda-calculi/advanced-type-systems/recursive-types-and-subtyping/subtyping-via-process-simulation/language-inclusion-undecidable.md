# Undecidability of completed-language inclusion for deterministic normed BPA

No algorithm decides, for all pairs of deterministic normed BPA processes $p,q$ given by finite equations, whether $L(p)\subseteq L(q)$. Here $L$ is the completed language. The deterministic presentations have at most one continuation per action at each variable; normed means that every variable of each presentation can reach the empty process by a finite sequence of actions.

## Depends on

- [Completed language of a BPA process](completed-language.md)
- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

The proof uses the undecidability of inclusion for simple languages (Friedman), restated for BPA in Theorem 2.6 of Groote and Hüttel.

## Expansion

The missing proof prerequisites are the grammar-side reduction for simple-language inclusion and its translation to completed BPA languages. Expand these into the effective construction, its inclusion criterion, and the correspondence between simple grammar productions and normed process equations.

## Sources

- J. F. Groote and H. Hüttel, [“Undecidable Equivalences for Basic Process Algebra”](https://doi.org/10.1006/inco.1994.1101), *Information and Computation* 115 (1994), 354–371, §2.2 and Theorem 2.6 (numbering of the [authors’ manuscript](https://www.lfcs.inf.ed.ac.uk/reports/91/ECS-LFCS-91-169/ECS-LFCS-91-169.ps)).
- E. P. Friedman, [“The inclusion problem for simple languages”](https://doi.org/10.1016/0304-3975(76)90074-8), *Theoretical Computer Science* 1 (1976), 297–316.
