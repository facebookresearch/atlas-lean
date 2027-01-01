# Stability, non-wastefulness and the absence of justified envy

In a [school-choice problem](school-choice-model.md) with finitely many students and schools, a capacity-feasible matching is stable if and only if it satisfies all three conditions:

1. It is individually rational.
2. It is non-wasteful: whenever a student prefers a school to their assignment, that school is full.
3. It eliminates justified envy: whenever a student prefers a school to their assignment, every student assigned to that school has higher priority there.

There exist school-choice problems with an individually rational matching that eliminates justified envy but is wasteful. Such a matching is not stable.

## Depends on

- [The school-choice model and stability](school-choice-model.md)

## Proof depends on

- [Blocking pairs: waste and justified envy](blocking-pairs.md)
- [Priority prefixes at one school](priority-prefixes-at-one-school.md): for the existence of a wasteful assignment without justified envy.

## Expansion

Check the three conditions against the blocking-pair convention, including schools of capacity zero. For the example, take a school with one seat and a single willing student.

## Sources

- The equivalence and the example of a wasteful matching without justified envy are derived here. The model uses the [many-to-one blocking-pair condition](../stable-matching-mechanisms-and-incentives/blocks.md) with [empty seats ranked last](../rural-hospitals-theorem/single-ranked-last.md).
