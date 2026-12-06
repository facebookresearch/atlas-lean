# Semantic laws of PRSPDL

PRSPDL has mutually defined formulas (atoms, falsity,
implication and boxes) and programs (atomic actions, two recovery operations, two storage
operations, tests, sequencing, parallel composition and iteration), with no choice constructor.
In every separated model, each interpreted program gives a Kripke model on the same states.
Parallel execution decomposes the source, runs the two component programs, and recomposes
their results into the target. Recovery extracts a component of the source; storage makes the
source a component of the target. Tests, sequencing, iteration and truth have the ordinary PDL
semantics. Satisfiability means truth somewhere in some separated model; validity means truth
everywhere in every such model. The variable-free fragment excludes propositional atoms
throughout formulas and program tests, while allowing atomic programs.

Following `Satisfiable` and `Valid`, their state carriers lie in `Type (max u v)`; the local
semantic clauses hold for carriers in any universe `w`.

## Sources

- M. Rybakov and D. Shkatov, "Complexity and expressivity of propositional dynamic logics with finitely many variables", Logic Journal of the IGPL 26(5):539–547 (2018), doi:10.1093/jigpal/jzy014, Section 2; arXiv:1901.06407v1, https://arxiv.org/abs/1901.06407v1.
