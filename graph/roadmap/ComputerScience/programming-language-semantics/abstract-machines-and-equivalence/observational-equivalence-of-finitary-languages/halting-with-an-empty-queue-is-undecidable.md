# Halting of queue machines with an empty queue is undecidable

There is no algorithm that decides, given a [queue machine with add and fetch states](queue-machines-with-add-and-fetch-states.md), whether it halts with an empty queue.

More precisely, there is an algorithm that, given a [tag system](../../../../TheoryOfComputation/equivalence-of-models/tag-systems/tag-systems-and-cyclic-tag-systems.md) with deletion number $\beta\ge2$ and a word $w$, computes a queue machine that halts with an empty queue if and only if the tag system reaches from $w$ a word of length less than $\beta$.

## Depends on

- [Queue machines with add and fetch states](queue-machines-with-add-and-fetch-states.md)
- [Tag systems](../../../../TheoryOfComputation/equivalence-of-models/tag-systems/tag-systems-and-cyclic-tag-systems.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The halting problem for binary tag systems is undecidable](../../../../TheoryOfComputation/equivalence-of-models/tag-systems/the-halting-problem-for-binary-tag-systems-is-un.md)

## Related results

- [Halting for deterministic channel machines is undecidable](../../../../Logic/temporal-logic/model-checking-and-infinite-state-verification/timed-and-infinite-state-verification/metric-temporal-logic-and-mitl-synthesis/halting-for-deterministic-channel-machines-is-undecidable.md)

## Expansion

The machine keeps the current word of the tag system in the queue, followed by an end marker, and turns the queue once for every step. Look for a published statement for halting with an empty queue and cite it with an exact place.

## Sources

- The statement and its proof are derived here.
