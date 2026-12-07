# Tseitin transformation

- [Complementary literal](neg-lit.md)
- [Tseitin clauses for a conjunction](and-clauses.md)
- [Tseitin clauses for a disjunction](or-clauses.md)
- [Tseitin clauses for an implication](imp-clauses.md)
- [One step of the Tseitin encoding](tseitin-step.md)
- [One step of the accumulating Tseitin builder](acc-step.md)
- [Connective count of a propositional formula](connective-count.md)
- [Tseitin encoding with gates numbered from $k$](tseitin-aux.md)
- [Accumulating Tseitin builder](tseitin-acc.md)
- [The accumulating Tseitin builder agrees with the reference encoding](tseitin-acc-eq.md)
- [Tseitin CNF](tseitin.md)
- [The Tseitin CNF reorders the reference encoding](tseitin-eq.md)
- [Tseitin CNF with $\bot$ false](tseitin-bot.md)

## Size

- [Number of defining clauses in the Tseitin encoding](length-tseitin-aux.md)
- [Number of clauses of the Tseitin CNF](length-tseitin.md)
- [Tseitin clauses have at most three literals](length-le-three-of-mem-tseitin.md)

## Literal semantics and gate clauses

- [Truth value of a literal](lit-val.md)
- [Satisfying a concatenation of CNF formulas](satisfies-append.md)

## The invariant of one encoding step

- [Gate variables in a range](is-gate.md)
- [Allowed variables for a gate range](allowed.md)
- [Functions of the atom variables](atom-dependent.md)
- [Tseitin encoding invariant](spec.md)
- [Satisfaction depends only on the occurring variables](satisfies-of-agree.md)
- [Value of a proposition read off the atom variables](atom-val.md)
- [Correctness invariant of the Tseitin encoding](spec-tseitin-aux.md)

## Main theorems

- [Tseitin correctness](eval-bool-iff-exists-satisfies-tseitin.md)
- [Equisatisfiability of the Tseitin transformation](cnf-sat-tseitin-bot-iff.md)
