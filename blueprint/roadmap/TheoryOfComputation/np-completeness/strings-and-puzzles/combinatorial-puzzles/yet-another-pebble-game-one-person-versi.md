# YET ANOTHER PEBBLE GAME (one-person version) is NP-complete

The decision problem [YET ANOTHER PEBBLE GAME (one-person version)](yet-another-pebble-game-one-person-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [YET ANOTHER PEBBLE GAME (one-person version) belongs to NP](yet-another-pebble-game-one-person-mem-n.md), and [SAT reduces to YET ANOTHER PEBBLE GAME (one-person version)](sat-dec-poly-many-one-red-yet-another-pe.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Yet Another Pebble Game One Person Dec](yet-another-pebble-game-one-person-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [YET ANOTHER PEBBLE GAME (one-person version) belongs to NP](yet-another-pebble-game-one-person-mem-n.md)
- [SAT reduces to YET ANOTHER PEBBLE GAME (one-person version)](sat-dec-poly-many-one-red-yet-another-pe.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Johnson (1983), problem [4], comment; Kasai, Adachi and Iwata (1979).
