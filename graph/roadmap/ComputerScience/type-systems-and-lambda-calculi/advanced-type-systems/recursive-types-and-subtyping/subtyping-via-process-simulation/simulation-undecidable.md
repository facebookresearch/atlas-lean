# Undecidability of simulation for deterministic normed BPA

No algorithm decides on every pair of deterministic normed BPA processes $p,q$ whether $q$ simulates $p$. Inputs are finite presentations and designated processes. There is at most one continuation for each action at each variable, and every variable can reach the empty process in finitely many steps. The question asks only for simulation of $p$ by $q$, not simulation in both directions.

## Depends on

- [Simulation between BPA process words](process-simulation.md)
- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Undecidability of completed-language inclusion for deterministic normed BPA](language-inclusion-undecidable.md)
- [A fresh final action tests completed-language inclusion](fresh-action-test.md)

## Sources

- J. F. Groote and H. Hüttel, [“Undecidable Equivalences for Basic Process Algebra”](https://doi.org/10.1006/inco.1994.1101), *Information and Computation* 115 (1994), 354–371, Theorem 3.2 and its proof (numbering of the [authors’ manuscript](https://www.lfcs.inf.ed.ac.uk/reports/91/ECS-LFCS-91-169/ECS-LFCS-91-169.ps)).
