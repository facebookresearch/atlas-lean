# BOYCE-CODD NORMAL FORM VIOLATION is NP-complete

The decision problem [BOYCE-CODD NORMAL FORM VIOLATION](boyce-codd-normal-form-violation-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [BOYCE-CODD NORMAL FORM VIOLATION belongs to NP](boyce-codd-normal-form-violation-mem-np.md), and [SAT reduces to BOYCE-CODD NORMAL FORM VIOLATION](sat-dec-poly-many-one-red-boyce-codd-nor.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Boyce Codd Normal Form Violation Dec](boyce-codd-normal-form-violation-dec.md)
- [NP-complete decision problems](../../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [BOYCE-CODD NORMAL FORM VIOLATION belongs to NP](boyce-codd-normal-form-violation-mem-np.md)
- [SAT reduces to BOYCE-CODD NORMAL FORM VIOLATION](sat-dec-poly-many-one-red-boyce-codd-nor.md)
- [Cook–Levin theorem](../../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Garey and Johnson (1979), [SR29]; Beeri and Bernstein (1979).
