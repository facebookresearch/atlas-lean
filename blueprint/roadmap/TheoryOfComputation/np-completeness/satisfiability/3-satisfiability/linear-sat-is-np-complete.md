# LINEAR SAT is NP-complete

The decision problem [LINEAR SAT](linear-sat-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [LINEAR SAT belongs to NP](linear-sat-mem-np.md), and [SAT reduces to LINEAR SAT](sat-dec-poly-many-one-red-linear-sat.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Linear Sat Dec](linear-sat-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [LINEAR SAT belongs to NP](linear-sat-mem-np.md)
- [SAT reduces to LINEAR SAT](sat-dec-poly-many-one-red-linear-sat.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](np-hard-of-poly-many-one-red.md)

## Sources

- Porschen, Speckenmeyer and Zhao (2009).
