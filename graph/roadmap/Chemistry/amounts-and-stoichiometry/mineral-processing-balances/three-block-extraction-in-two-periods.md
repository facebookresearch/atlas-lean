# Block extraction plans with precedence

Consider three blocks $A$, $B$, $C$ and two periods, where $A$ must be extracted strictly before $B$ and $C$ is unconstrained. Each block
has positive tonnage, grade and recovery fractions in $[0, 1]$, a commodity price and a cost per tonne, and its value is the revenue
of the recovered commodity minus the extraction cost. A plan assigns each block to at most one period, respects nonnegative tonnage
capacities in each period and the precedence (if $B$ is extracted in a period, $A$ is extracted in an earlier one). Geomechanical
feasibility is a supplied constraint, not a certified safety property, and acyclic precedence alone does not make a plan feasible.

## Expansion

- Specify the value data independently of feasibility. Keep the supplied
  geomechanical constraint separate from the tonnage and precedence tests.
- Formalize optional extraction in the two periods and its binary encoding.
  Use the mandatory start and precedence rows only on selected blocks,
  without replacing the two capacities by a constant machine count.
- A comparison with a production model must account for its choices of
  blocks, periods and value conventions. Ultimate-pit algorithms remain
  a separate topic.

## Depends on

- [Finite set](../../../SetTheory/finite-sets/finite-set.md)
- [Binary relation as a set of ordered pairs](../../../SetTheory/sets-functions-relations/binary-relations-as-sets-of-pairs/binary-relation.md)

## Proof depends on

None.

## Related results

- [Start and precedence rows for mandatory activities](start-and-precedence-rows-for-mandatory-activities.md)
- [Bijection between optional block extraction plans and binary arrays](binary-array-bijection-for-optional-blocks.md)
- [Binary precedence rows and start-time precedence on selected blocks](optional-block-precedence-as-start-time-row.md)

## Sources

- T. B. Johnson, [*Optimum Open Pit Mine Production Scheduling*](https://openalex.org/W1551276924), PhD thesis, University of California, Berkeley, 1968 (not read; unverified).
- O. Koné, C. Artigues, P. Lopez and M. Mongeau, [*Event-based MILP models for resource-constrained project scheduling problems*](https://www.math.univ-toulouse.fr/~mongeau/COR-authors.pdf), author version, §2.1, p. 5, (4), (6) and the expression after (9), for the scheduling convention only, not the block model.
