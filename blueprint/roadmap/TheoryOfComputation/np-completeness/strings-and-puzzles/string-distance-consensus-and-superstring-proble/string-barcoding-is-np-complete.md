# STRING BARCODING is NP-complete

The decision problem [STRING BARCODING](string-barcoding-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [STRING BARCODING belongs to NP](string-barcoding-mem-np.md), and [SAT reduces to STRING BARCODING](sat-dec-poly-many-one-red-string-barcodi.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [String Barcoding Dec](string-barcoding-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [STRING BARCODING belongs to NP](string-barcoding-mem-np.md)
- [SAT reduces to STRING BARCODING](sat-dec-poly-many-one-red-string-barcodi.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Lancia and Rizzi (2006); Rash and Gusfield (2002).
